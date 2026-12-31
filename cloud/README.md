# VentiCorn on Cloud Run

This optional service reads one versioned proof library from Firestore. It serves the Acorn source for the Top 100 theorems in [library.json](library.json), replays their shared library, and generates fresh certificates for individual theorem modules. The command-line prover has no cloud dependency.

## Use the private service

Run the following as a developer who can invoke the VentiMath service. Use a Google Cloud account with that permission. The local proxy attaches an identity token to requests. Keep the proxy on loopback.

```sh
gcloud run services proxy venticorn-proofs --project=ventimath --region=us-central1 --port=8080
```

In another terminal, try the catalog, Euclid's algorithm, and a full replay.

```sh
curl --fail http://127.0.0.1:8080/v1/library
curl --fail http://127.0.0.1:8080/v1/theorems/69
curl --fail -X POST http://127.0.0.1:8080/v1/theorems/69/prove
curl --fail -X POST http://127.0.0.1:8080/v1/check
```

| Request | Result |
|---|---|
| GET /v1/health | Process health, without contacting Firestore |
| GET /v1/library | Pinned SHA-256, check count, theorem names and numbers |
| GET /v1/library.zip | Exact project, including sources, certificates and license |
| GET /v1/theorems/63 | Cantor's theorem and its Acorn source |
| POST /v1/check | Strict replay of every implementation in a fresh directory |
| POST /v1/theorems/63/prove | New certificates for the selected module and a full strict replay |

Use the theorem numbers returned by `GET /v1/library` to select a theorem on the deployed service. Catalog requests take no body or query string. A proof request deletes the selected module's existing certificates in a private temporary copy. VentiCorn searches using the existing proof outline and prerequisite theorems. It then replays the entire library with the replacement certificates before returning them. For example, #23 searches the three goals of the final theorem module and replays the 258 steps of the half-angle construction as prerequisites. Returned proofs are temporary. The service never writes them back.

A missing theorem returns 404. A failed check returns 422. Unknown server errors return 500. User-supplied archives, checker options, paths and database IDs are never accepted.

## Submit a theorem

Use the same authenticated connection to submit a new theorem in Acorn syntax. These endpoints are for trusted developers. A single request can supply the statement alone or include a proof outline.

```sh
curl --fail-with-body http://127.0.0.1:8080/v1/prove \
  -H 'Content-Type: text/plain' --data-binary @- <<'ACORN'
from nat import Nat

theorem swap(a: Nat, b: Nat) {
    a + b = b + a
}
ACORN
```

To try a file and see the first unresolved step, use the following command.

```sh
curl --fail-with-body http://127.0.0.1:8080/v1/review \
  -H 'Content-Type: text/plain' --data-binary @submission.ac
```

- `/v1/prove` runs fresh proof search for the submitted module. Each goal gets up to 2 seconds and 2,000 activations. The search process has a 15-second deadline.
- `/v1/review` runs shallow search only. It stops at the first warning and never retries with deeper search. Even shallow search can supply missing reasoning. A pass says that VentiCorn could prove the obligations under the given hypotheses. It cannot grade a student's reasoning or detect that the statement differs from an assigned problem.
- On success, the service copies only the submitted source and new certificates into a second clean copy of the library. Strict replay checks the whole project, including the submitted module. The response includes the checked source, its digest, the library digest, proof certificates, counts and elapsed time. Nothing from the request is added to Firestore.
- An unverified attempt returns 422. Where available, `line` is the one-based source line and `goal` names the failed obligation. A timeout or exhausted search leaves the claim open. No partial certificates are returned. Malformed requests return 400, oversized bodies 413 and unsupported media types 415.
- Send at most 8,192 bytes of UTF-8 plain text. Use ASCII identifiers, up to 16 modules from the pinned library, one import per line, optional `numerals`, and exactly one named theorem with an optional `by` block. Local `let` bindings are supported. Axioms, nested theorems and extra top-level declarations are forbidden. The server removes line comments, normalizes CRLF and preserves line numbers. The theorem has a limit of 1,800 tokens and 48 nested delimiters. The service returns at most 64 certificates totaling 512 KiB in JSON Lines. A citation that generates zero obligations does not count as a new proof.

## Storage and trust

The explicit project is set through VENTICORN_PROJECT. The Firestore document is proofBundles/{sha256} in the default database. Its bundle field holds raw ZIP bytes. The other fields match [library.json](library.json). The deployment pins that file, verifies the bytes against its digest, and caches only the matching bytes per worker. Later replays still execute the checker. The ZIP contains a format 27 project with no surface-only targets. The checker must report the expected goal and implementation counts with zero searches, skips or unused certificates.

The Cloud Run service requires authenticated invocation. Its dedicated runtime identity has a custom role containing only datastore.entities.get on the default database. This permits reads of individual documents by key throughout that database. The code always requests the pinned key. The publisher runs separately with create and get privileges. No Firestore client rules were changed. See [Firestore IAM permissions](https://cloud.google.com/firestore/docs/security/iam) and [Cloud Run developer authentication](https://cloud.google.com/run/docs/authenticating/developers).

## Local checks

From the repository root, use a Python 3.12 environment with the optional dependencies. Set VENTICORN_CHECKER to the path of a VentiCorn 0.3.0 executable for this host.

```sh
python3 -m pip install -r cloud/requirements.txt
python3 -B tests/proof_server_test.py
curl --fail http://127.0.0.1:8080/v1/library.zip -o library.zip
export VENTICORN_TEST_ZIP="$PWD/library.zip"
python3 -B tests/proof_library_test.py
python3 -B tests/proof_submission_test.py
```

For the emulator integration test, start a local Firestore emulator for demo-venticorn on a free loopback port and set FIRESTORE_EMULATOR_HOST to 127.0.0.1 followed by the port. The integration test uses only that emulator. The other tests use mocks or local files. The test suite skips archive tests without both file paths and skips the emulator test without its host.

## Publish an approved library

Generate a new library in a separate directory, preserve source attribution, and check the whole project with `venticorn check --strict --lib PROJECT --jobs 4 --timing`. Compare all previous source and certificate files and measure fresh search as well as replay. Review the source and new pin in library.json together. The pin contains the archive byte count, SHA-256, implementation count, number of checks and per-module target names and check counts.

With the intended project's application default credentials, the command below runs a strict precheck, creates the pinned document once, then reads and checks the result. A duplicate is accepted only if the stored content matches exactly. The publisher has no update or delete path. Test with the emulator first.

```sh
FIRESTORE_EMULATOR_HOST=127.0.0.1:8081 python3 -m cloud.publish --project demo-venticorn --checker "$VENTICORN_CHECKER" library.zip
```

For a live upload, omit the emulator variable and pass the explicit VentiMath project. Deployment is separate from publication. Updating the deployment pin selects a new document without modifying any existing library.

## Deploy the service

The staged build uses the Linux x64 VentiCorn 0.3.0 executable. Both the preparation script and the container build check the release hash. The source context contains eight files and excludes credentials, local projects, the publisher and build products other than the checker. Use the existing service account and project. The commands below incur cloud build and hosting costs.

```sh
context="$(mktemp -d)/runtime"
python3 cloud/prepare_context.py files/release/v0.3.0/venticorn-v0.3.0-linux-x64 "$context"
gcloud run deploy venticorn-proofs --project=ventimath --region=us-central1 \
  --source="$context" --service-account=venticorn-proofs@ventimath.iam.gserviceaccount.com \
  --set-env-vars=VENTICORN_PROJECT=ventimath --no-allow-unauthenticated --invoker-iam-check \
  --min=0 --max=1 --min-instances=0 --max-instances=1 \
  --cpu=2 --memory=1Gi --cpu-throttling --concurrency=1 --timeout=100s
```

After deployment, verify anonymous rejection, health, ZIP digest, the replay count and proof generation for each module. To roll back, route traffic to the last verified revision. Each revision includes its own pin.
