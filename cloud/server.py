"""Private HTTP interface for the live catalog. Cloud Run IAM authenticates callers."""

from threading import Lock

from flask import Flask, Response, request
from werkzeug.exceptions import HTTPException

from cloud import submission
from cloud.catalog import LiveCatalog
from cloud.proof_library import ProofError


def create_app(library=None):
    app = Flask(__name__, static_folder=None)
    app.config["MAX_CONTENT_LENGTH"] = submission.MAX_SOURCE + 1
    init_lock = Lock()

    provider = None

    def backend():
        nonlocal provider
        if library is not None:
            return library
        with init_lock:
            if provider is None:
                provider = LiveCatalog.from_env()
        return provider.current()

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
        return submission.run(backend(), claim, shallow=request.endpoint == "review")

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
