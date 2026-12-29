"""Measure the first and subsequent saves in a disposable manifest workspace."""
import argparse
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests"))
from lsp_session import LspSession


def run(server, source):
    source = source.resolve(strict=True)
    root = next(p for p in source.parents if (p / "acorn.toml").is_file())
    with tempfile.TemporaryDirectory(prefix="venticorn-profile-") as temp:
        work = Path(temp).resolve()
        for path in [root / "acorn.toml", *root.rglob("*.ac")]:
            if path.is_symlink() or not path.is_file():
                continue
            dest = work / path.relative_to(root)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest)
        target = work / source.relative_to(root)
        text = target.read_text()
        uri = target.as_uri()
        env = os.environ.copy()
        env.pop("VENTICORN_LIBRARY", None)
        start = time.monotonic()
        session = LspSession(server.resolve(strict=True), env, cwd=temp)
        try:
            def request(method, params):
                response = session.request(method, params)
                if "error" in response:
                    raise RuntimeError(response["error"])
                return response["result"]

            request("initialize", {"processId": None, "rootUri": work.as_uri(), "capabilities": {}})
            session.notify("initialized", {})
            print(json.dumps({"initialize_seconds": time.monotonic() - start}))
            doc = {"uri": uri}
            session.notify("textDocument/didOpen", {"textDocument": dict(doc, version=1, text=text, languageId="acorn")})
            previous = None
            for version in (1, 2):
                if version == 2:
                    text += "\n// profile save\n"
                    target.write_text(text)
                    session.notify("textDocument/didChange", {"textDocument": dict(doc, version=version), "contentChanges": [{"text": text}]})
                start = time.monotonic()
                session.notify("textDocument/didSave", {"textDocument": doc, "text": text})
                while True:
                    p = request("acorn/progress", {})
                    if p["buildId"] not in (None, previous) and p["finished"]:
                        break
                    if time.monotonic() - start > 300:
                        raise TimeoutError("save did not complete")
                    time.sleep(0.01)
                previous = p["buildId"]
                print(json.dumps({"save": version, "seconds": time.monotonic() - start, "done": p["done"], "total": p["total"]}))
        finally:
            session.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("server", type=Path)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    run(args.server, args.source)
