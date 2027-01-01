"""Private HTTP interface for the live catalog. Cloud Run IAM authenticates callers."""

from threading import Lock

from flask import Flask, Response, request
from werkzeug.exceptions import HTTPException

from cloud import submission
from cloud.catalog import LiveCatalog
from cloud.proof_library import ProofError, ProverTimeout


def create_app(library=None):
    app = Flask(__name__, static_folder=None)
    app.config["MAX_CONTENT_LENGTH"] = submission.MAX_SOURCE + 1
    init_lock = Lock()

    provider = None

    def backend(**selection):
        nonlocal provider
        if library is not None:
            return library
        with init_lock:
            if provider is None:
                provider = LiveCatalog.from_env()
        return provider.current(**selection)

    @app.before_request
    def reject_inputs():
        if request.query_string:
            return {"error": "Query parameters are unsupported"}, 400
        if request.endpoint in ("prove", "review"):
            if request.mimetype != "text/plain" or request.content_encoding:
                return {"error": "Send uncompressed text/plain Acorn source"}, 415
            if (request.content_length or 0) > submission.MAX_SOURCE:
                return too_large(None)
            return None
        if request.content_length or request.stream.read(1):
            return {"error": "Query parameters and request bodies are unsupported"}, 400

    @app.errorhandler(submission.InvalidSubmission)
    def invalid(error):
        return {"error": str(error)}, 400

    @app.errorhandler(submission.Unproved)
    def unverified(error):
        return error.details, 422

    @app.errorhandler(413)
    def too_large(error):
        return {"error": "Source exceeds 8192 bytes"}, 413

    @app.post("/v1/prove", endpoint="prove")
    @app.post("/v1/review", endpoint="review")
    def submit():
        data = request.get_data()
        if len(data) > submission.MAX_SOURCE:
            return too_large(None)
        claim = submission.parse(data)
        return submission.run(
            backend(imports=claim.imports), claim, shallow=request.endpoint == "review"
        )

    @app.errorhandler(ProverTimeout)
    def timed_out(error):
        return {"error": "Proof checking timed out", "status": "unverified"}, 504

    @app.errorhandler(ProofError)
    def proof_failure(error):
        return {"error": "Proof verification failed"}, 422

    @app.errorhandler(Exception)
    def failure(error):
        if isinstance(error, HTTPException):
            return error
        return {"error": "Internal server error"}, 500

    @app.get("/v1/health")
    def health():
        return {"ok": True}

    @app.get("/v1/library")
    def catalog():
        lib = backend(metadata=True)
        info = lib.catalog()
        extra = getattr(lib, "extended", None)
        if extra is None:
            return info
        topics = {
            t["number"]: dict(t, project="base")
            for t in info["theorems"]
            if isinstance(t, dict)
        }
        for t in extra.spec["theorems"]:
            if t["number"] in topics:
                topics[t["number"]]["extended_module"] = t["module"]
            else:
                topics[t["number"]] = dict(t, project="extended")
        return {
            "topics": [topics[n] for n in sorted(topics)],
            **info,
            "extended": {
                **extra.spec,
                "cache": extra.status(),
                "scope_cache": {str(n): s.status() for n, s in extra.scopes.items()},
            },
            "topic_count": len(set(lib.theorems) | set(extra.entries)),
        }

    @app.get("/v1/library.zip")
    def archive():
        lib = backend()
        response = Response(lib.archive(), mimetype="application/zip")
        response.headers.set(
            "Content-Disposition", "attachment", filename=f"venticorn-{lib.digest}.zip"
        )
        return response

    @app.post("/v1/check")
    def check():
        return backend().check()

    @app.get("/v1/extended/library.zip.xz")
    @app.get("/v1/extended/theorems/<int:number>/library.zip.xz")
    def extended_archive(number=None):
        extra = getattr(backend(metadata=True), "extended", None)
        if extra is None or (number is not None and number not in extra.entries):
            return {"error": "Missing project"}, 404
        return Response(
            extra.select(number).archive(),
            mimetype="application/x-xz",
            headers={
                "Content-Disposition": "attachment; filename=venticorn-extended.zip.xz"
            },
        )

    @app.post("/v1/extended/check")
    def full_replay():
        extra = getattr(backend(metadata=True), "extended", None)
        if extra is None:
            return {"error": "Missing project"}, 404
        return extra.check()

    @app.get("/v1/extended/theorems/<int:number>")
    @app.post("/v1/extended/theorems/<int:number>/check", endpoint="extended_check")
    @app.post("/v1/extended/theorems/<int:number>/prove", endpoint="extended_prove")
    def extended_theorem(number):
        extra = getattr(backend(metadata=True), "extended", None)
        if extra is None or number not in extra.entries:
            return {"error": "Unknown extended theorem"}, 404
        if request.method != "POST":
            return extra.detail(number)
        return extra.check(number, prove=request.endpoint == "extended_prove")

    @app.get("/v1/theorems/<int:number>")
    @app.post("/v1/theorems/<int:number>/prove")
    def theorem(number):
        lib = backend(number=number, metadata=request.method != "POST")
        extra = getattr(lib, "extended", None)
        if extra and number in extra.entries and number not in lib.theorems:
            return (
                extra.check(number, prove=True)
                if request.method == "POST"
                else extra.detail(number)
            )
        try:
            return (
                lib.prove(number) if request.method == "POST" else lib.theorem(number)
            )
        except KeyError:
            return {"error": "Unknown theorem"}, 404

    return app
