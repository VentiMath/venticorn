"""Private HTTP interface for a pinned library. Cloud Run IAM authenticates callers."""

from threading import Lock

from flask import Flask, Response, request
from werkzeug.exceptions import HTTPException

from cloud.proof_library import Library, ProofError


def create_app(library=None):
    app = Flask(__name__, static_folder=None)
    init_lock = Lock()

    def backend():
        nonlocal library
        with init_lock:
            if library is None:
                library = Library.from_env()
            return library

    @app.before_request
    def reject_inputs():
        # Only the numeric theorem ID in the URL is caller-controlled.
        if request.query_string or request.content_length or request.stream.read(1):
            return {"error": "Query parameters and request bodies are unsupported"}, 400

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
        return backend().catalog()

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

    @app.get("/v1/theorems/<int:number>")
    @app.post("/v1/theorems/<int:number>/prove")
    def theorem(number):
        lib = backend()
        try:
            return (
                lib.prove(number) if request.method == "POST" else lib.theorem(number)
            )
        except KeyError:
            return {"error": "Unknown theorem"}, 404

    return app
