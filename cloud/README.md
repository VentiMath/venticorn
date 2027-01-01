# VentiCorn on Cloud Run

The private prover reads a single live catalog from Firestore. Use `GET /v1/library` for the current Top 100 list and foundations. A trusted publisher can add checked theorems while the service is running. The next request sees the addition. Local command-line proofs have no cloud dependency.

## Use the private service

Run the following as a developer who can invoke the VentiMath service. Use a Google Cloud account with that permission. The local proxy attaches an identity token to requests. Keep the proxy on loopback.

```sh
gcloud run services proxy venticorn-proofs --project=ventimath --region=us-central1 --port=8080
```

In another terminal, try the catalog, Euclid's algorithm and a full replay of the compact project.

```sh
curl --fail http://127.0.0.1:8080/v1/library
curl --fail http://127.0.0.1:8080/v1/theorems/69
curl --fail -X POST http://127.0.0.1:8080/v1/theorems/69/prove
curl --fail -X POST http://127.0.0.1:8080/v1/check
```

| Request | Result |
|---|---|
| GET /v1/health | Process health, without contacting Firestore |
| GET /v1/library | Combined topics, foundations, project digests and check counts |
| GET /v1/library.zip | Compact project with sources, certificates and license |
| GET /v1/theorems/63 | Cantor's theorem and its Acorn source |
| POST /v1/check | Strict replay of every compact implementation in a fresh directory |
| POST /v1/theorems/63/prove | Fresh search and strict replay of the selected module |

Use the theorem numbers returned by `GET /v1/library` to select a theorem on the deployed service. Catalog requests take no body or query string. The prover removes the selected module’s certificates from a temporary copy. It searches from the original proof outline, then strictly checks the new certificates against a separate, pristine copy of the signed sources. No request changes the saved proofs.

A compact proof request loads the named module and its transitive dependencies. A submission starts from its imports. Both include the prelude, references that occur only in certificates and complete packages when an interface is used. The checker verifies the selected project once and reuses the result for the same set of modules on that worker. It always checks the new certificates in a clean project. A new signed index starts with no verified scopes.

Two numbered theorems often use the same lemma. The first time a worker checks a new selection it can reuse verified prerequisites from other numbered theorems under the same signed index. Each match includes the sources, certificates, package and transitive dependencies, including references found only in proof steps. On a partial match the checker replays the saved target, its package and any new prerequisites. If the selection has no matching checks or cannot be partitioned safely, the checker replays the whole selection. Eviction drops the selection's verified flag. Verified prerequisites remain available until the worker or signed index changes.

Only the original signed project can contribute this evidence. The service releases the compact replay helper before starting a fresh search. The search process can then load just the statements of verified imports. It searches every target goal with the learned scorer and writes only candidate proof rows. It cannot update manifests or verification caches.

The search process can omit imports used only inside previously checked theorem proofs. It does this in memory for simple dependency modules, leaving the target, prelude and package files intact. An omitted module can still contain facts useful to automation. If reducing the imports prevents elaboration or exhausts a search, the process discards the attempt and starts over once with all imports.

Fresh search for a signed compact theorem allows up to 3 seconds and 2,000 activations per goal. Both attempts share a 30-second process deadline. A terminal goal timeout in the cloud worker returns HTTP 504 with status `unverified`. The service discards all partial results.

A separate strict replay process checks the new rows with all original imports. It receives one request in a clean copy of the project and exits. The number of successful checks must match the target exactly. A failed or incomplete report fails the request. Install the replay helper and checker from the same build. Without a configured helper the service uses the ordinary checker. Submissions and full audits always use their existing checks.

`checked` counts the obligations in the selected project, including verified prerequisites. A replacement keeps this count unchanged and a submission adds its new obligations. `catalog_checks` gives the total in the signed compact catalog. `module_checked` counts the newly generated certificates. `replayed_now` counts actual checks on this request, including the saved module and its replacement on first use. For compact proofs, `base_reused` indicates a previously verified selection. On a first request, `shared_checks` counts obligations already checked for other selections. On an exact repeat `shared_checks` is zero and `replayed_now` counts only the replacement. `base_sha256` always identifies the complete signed export.

`GET /v1/library.zip` still downloads the whole compact archive. `POST /v1/check` always replays it from scratch. The 45-second project and 30-second single-module deadlines are unchanged.

A missing theorem returns 404. A failed check returns 422. A checker timeout returns 504 with status `unverified`. Unknown server errors return 500. User-supplied archives, checker options, paths and database IDs are never accepted.

## Larger proofs

The signed index can also describe an extended proof project. This project has its own definitions and package interfaces. It shares one set of prerequisites across the larger results. Ordinary submissions and the original ZIP keep using the compact project.

- `GET /v1/library` gives the full list in `topics` and its distinct count in `topic_count`. For compatibility, `theorems` and the top-level counters still describe the compact ZIP. The `extended` field gives the other entries, their imported modules, named conclusions and certificate counts.
- `GET /v1/extended/theorems/96` shows the finite-family proof. An existing compact version stays available at its original route. A number available only in the extended project also works on the original numbered route.
- `POST /v1/extended/theorems/2/check` replays the saved proof. The first project on a worker checks every implementation. For subsequent projects the worker can reuse identical verified prerequisites. It always rechecks the requested module or its enclosing package. `POST /v1/extended/check` forces the general project to be checked again.
- `POST /v1/extended/theorems/2/prove` regenerates the final module where `fresh_search` is true. The worker removes its saved certificates in a temporary directory, regenerates them from the outline, then checks them in another clean copy. The calculus entry in `real.ftc` supports replay only. The compact Part I entry still supports fresh search.
- `GET /v1/extended/library.zip.xz` downloads the signed project's compressed bytes. Decompress with `xz -dk`, unzip to an empty directory, then use `venticorn check --lib <directory> --strict --jobs 2 --timing`.
- `GET /v1/extended/theorems/15/library.zip.xz` downloads the smaller project used for both parts of the fundamental theorem of calculus. `POST /v1/extended/theorems/15/check` verifies that project on its first use, then replays just the FTC module on repeat requests. No unrelated sibling files from the real number package are required. The ordinary `/v1/theorems/15` entry still covers Part I.

For a numbered request, look up its number as a string in `extended.scopes`. When present, that entry supplies the digest, size, counts and layout for the selected project. Read its state in `extended.scope_cache`. Other numbered requests use the general `extended` digest and cache. Each project has its own verification result. Downloaded pages can be shared immediately after their hashes match. Verification takes a separate step.

Within one signed catalog, the worker can reuse a verified proof when its path, source, certificate bytes, prelude and transitive inputs match. The parser follows imports inside proofs and library references in certificate steps. The worker verifies every manifest before comparing proofs.

A public import depends on the entire package, including its interface. Inside a package, adding a sibling does not invalidate private proofs that never used it. For a changed package the checker still compares the interface with every implementation and checks all new or changed proofs. A sibling that imports its own interface depends on that whole package. An unsupported dependency graph falls back to full verification.

Some projects use an extracted directory with no interface. For instance, the calculus project includes the selected files in `real/` directly. A verified private implementation may supply proof evidence to an identical file in that extracted directory. Its same-directory dependencies must all match by the same rule, and external dependencies keep their full identities. This is one-way because the original package enforced stricter import visibility. A standalone proof cannot certify a private implementation. The worker still loads definitions under the new project’s own module IDs and visibility rules.

The private worker overlaps two module loaders with two certificate checkers. Each walk through imported modules visits shared dependencies once in the original order. The kernel shares immutable symbol and type data when importing a complete row of entries.

An instance keeps up to 896 module exports in memory. Each export contains the definitions and checked facts that importers can see. The key includes the module's canonical numeric ID and the IDs and keys of its resolved dependencies. A different file inventory can change those IDs and affect how a saved certificate is interpreted. In that case the worker rebuilds the export from the verified source. It elaborates the public statements in order and omits proof-local work only in previously verified imports. It never stores the local proof environments or the private implementations of interface packages in this cache.

The worker serializes large checks to stay within its memory budget. It reopens each signed project in a clean directory and checks the target or its whole package on every visit. The response field `imports_reused` counts modules whose definitions were already loaded. It measures different work from `shared_checks`, which counts proof obligations. A worker error drops the process and its exports. The next request can rebuild them from the signed sources. Fresh search on a large proof and a full general audit also release the exports before starting the independent checker. The next numbered replay can still reuse previously verified proof identities, but it will rebuild the required definitions. The next repeat can use the rebuilt definitions again.

The selected project still has to pass its own inventory and signature checks. The worker checks all outstanding files together with the requested result. It requires an exact per-file certificate count, zero searches and zero skips. A failed request adds no evidence. Generated proofs, student submissions and the compact library never supply prerequisites. A different signed index or a new worker starts empty. No verification status is written to Firestore. The general audit always runs in full.

Each signed layout lists page IDs in `blocks` and the corresponding digests in `pages`. The physical documents are named `data00`, `data01` and so on. When a layout has a `split`, its first bytes form a shared XZ stream of ZIP records. Its second stream contains the remaining records, project-specific manifest and ZIP directory. The decoded project must match its own signed digest and inventory. The service can fetch only the pages named by the FTC scope without loading the general archive. The signed index and compact library are separate.

The status `not_loaded` means this worker has not loaded the larger project. The status `loaded` means it has the bytes but has not finished checking the prerequisites. A project becomes `verified` once every obligation has strict replay evidence and the current request succeeds. The status can change on a new worker or a catalog update. The `checked` total includes verified prerequisites. Use `replayed_now` for the work done on this request, `module_checked` for the requested module and `base_reused` for reuse of prior work. For larger proofs, `reuse` is `none`, `shared` for a first check using another project's results, or `project` for a repeat. `shared_checks` counts checks saved by another project on this request. A fresh search also replays the generated proof, so `replayed_now` can include both the original and the replacement.

A catalog update must retain the signed `extended` field when adding compact entries. Use the publisher accompanying this service. A publisher from before extended support would drop the field. The on-demand data sits in `proofCatalog/live/extended` and is read only as needed. Proof pages have an 850 KiB limit, with a total compressed limit of 8 MiB. Only the signed extension may use the larger archive and replay budgets. Anonymous access, submission size and time limits, and the compact proof limits stay the same.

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
- On success, the service copies only the submitted source and new certificates into a second clean copy of the library. Strict replay checks every new obligation against the verified library. The response includes the checked source, its digest, the library digest, proof certificates, counts and elapsed time. Nothing from the request is added to Firestore.
- An unverified attempt returns 422. Where available, `line` is the one-based source line and `goal` names the failed obligation. A timeout or exhausted search leaves the claim open. No partial certificates are returned. Malformed requests return 400, oversized bodies 413 and unsupported media types 415.
- Send at most 8,192 bytes of UTF-8 plain text. Use ASCII identifiers, up to 16 modules from the current library, one import per line, optional `numerals`, and exactly one named theorem with an optional `by` block. Local `let` bindings are supported. Axioms, nested theorems and extra top-level declarations are forbidden. The server removes line comments, normalizes CRLF and preserves line numbers. The theorem has a limit of 1,800 tokens and 48 nested delimiters. The service returns at most 64 certificates totaling 512 KiB in JSON Lines. A citation that generates zero obligations does not count as a new proof.

## Publish a theorem

Start from the current export. Work in a clean directory, keep the license and earlier sources and certificates intact, and add the new Acorn modules under `src/`. For each Top 100 entry, use a path such as `src/top100/theorem_089_factor_and_remainder.ac` and end the module with the corresponding `top100_089_factor_and_remainder` theorem. Keep the `submission` module name free. Check the statement against the intended mathematical result before signing. A successful proof establishes the encoded statement.

The following example illustrates adding #89 to a project that lacks it. Build the checker and replay helper from the same checkout. Set `VENTICORN_CHECKER` and `VENTICORN_REPLAY` to their absolute paths. The publisher uses the replay helper to parse imports and certificate references before signing. Use the proxy above and an account with read and write access to the catalog. The signing key is a separate owner-only file outside the project and repository.

```sh
work="$(mktemp -d)"
curl --fail http://127.0.0.1:8080/v1/library.zip -o "$work/library.zip"
unzip -q "$work/library.zip" -d "$work/project"
# Add the reviewed Acorn source files in the project before generating certificates.
"$VENTICORN_CHECKER" verify top100.theorem_089_factor_and_remainder \
  --lib "$work/project" --force-search --save-results --jobs 1 --timeout 1 --activations 2000
python3 -m cloud.publish --project ventimath --checker "$VENTICORN_CHECKER" \
  --key "$HOME/.config/venticorn/catalog-ed25519.key" \
  --name '89=Polynomial factor and remainder theorems' "$work/project"
curl --fail http://127.0.0.1:8080/v1/theorems/89
```

Generate certificates for new prerequisites first. Repeat `--name` for multiple additions. A project ZIP also works. The publisher uses application default credentials or an explicit `--gcloud-account`. It preserves previous files except certificate manifests, checks the complete project, then regenerates and strictly replays each new theorem using only the dependencies the live service would select. Publication commits the signed index and changed parts together, conditional on the catalog still matching the original read. If another publisher got there first, start with a new export and reapply the additions. An identical retry writes nothing. After the commit, the publisher reads back, compares the bytes and checks the saved project.

## Foundations

The signed `GET /v1/library` response includes `foundations` keyed by slug.
For example, `foundations["multiplying-by-zero"]` contains the statement,
assumptions, explanation and references for that law. Top 100 numbers
remain in the separate `theorems` list. The initial set groups 75 references
under 30 concepts. A topic in `relatedTopics` has a direct or indirect
path to a selected version in the original 52-topic study. Each topic
appears at most once per concept. These curated links are a snapshot.
A missing link says nothing about whether a proof is possible.

Each reference gives a symbol of the form `file.ac:name` relative to
`src/`, a one-based line and a kind. A `theorem` has a zero-based
`goalIndex` in the module’s sibling `certs/<stem>.jsonl`. An
`assumption` is a law required by a typeclass. An `induction` reference
comes from an inductive type. Every entry links at least one checked
named theorem. Numbered proof routes remain for Top 100 entries.
For other results use the exact project export or submit a theorem
importing the relevant module to `/v1/prove`.

The publisher creates one small document per foundation at
`proofCatalog/live/foundations/{slug}` in the same conditional batch
as the signed index. A browser with the necessary access can retrieve a
single document. The prover uses the signed index, so it performs no
additional Firestore reads for these entries. All versions share the
original proof data. The publisher verifies the new documents after
commit. A regular theorem addition retains existing foundations.

## Shorten certificates and publish foundations

Use the [offline shortening pass](../docs/replay.md#shortening-a-library-before-distribution)
from a source build on a private working copy. Set `VENTICORN_OPTIMIZER`
to the new executable and `VENTICORN_CHECKER` to the independent release
checker. The first publication adds two source files. Skip the copy and
generation steps if they already exist in the export.

```sh
mkdir -p "$work/project/src/foundations"
cp cloud/foundations/*.ac "$work/project/src/foundations/"
for module in foundations.order foundations.lists
do
  "$VENTICORN_CHECKER" verify "$module" --lib "$work/project" \
    --force-search --save-results --jobs 1 --timeout 1 --activations 2000
done
"$VENTICORN_OPTIMIZER" check --lib "$work/project" --strict --shorten-certificates --jobs 4
"$VENTICORN_CHECKER" check --lib "$work/project" --strict --jobs 4 --timing
python3 -m cloud.publish --project ventimath --checker "$VENTICORN_CHECKER" \
  --key "$HOME/.config/venticorn/catalog-ed25519.key" \
  --foundations cloud/foundations.json --shorten "$work/project"
```

Without `--shorten`, the publisher rejects changes to existing certificate
files. With it, the publisher permits only proof-step deletions and the
corresponding premise renumbering. It preserves existing sources, goal
order and metadata, then strictly replays all certificates before signing
and again after read-back. A certificate-only update cannot change the
file inventory. If the smaller ZIP no longer needs a shared part, the
publisher deletes that obsolete part in the conditional batch. Repeating
the same publication requires no writes. No runtime deployment is needed.

## Storage and trust

The service verifies the signed index at `proofCatalog/live` in the default Firestore database. The index holds a module dependency graph and the layout of a single downloadable ZIP. Modules used by the same numbered theorems share documents under `parts`. Each numbered module keeps its own document. Only the document hashes and membership determine which bytes can be reused. A new theorem may split existing groups when it needs only some of their modules.

Listing the catalog reads only the index. A source lookup reads the ZIP directory and the requested theorem document. For verification the worker finds the selected file offsets in that directory, fetches missing groups and authenticates each group against the index. An arbitrary submission may need only some files in a group. Only the selected files enter its temporary project. Full downloads check the assembled ZIP digest as well. The worker retries once if the index changes during a read and never mixes two signed projects. Each strict replay requires every expected implementation, zero searches, zero skipped modules and no unused certificates.

Deploy the new reader before publishing with this layout. It also reads the previous format, which requires full replay. To migrate an existing signed project without adding a theorem, publish the identical ZIP and unchanged metadata once with the current publisher. Use this publisher for all subsequent updates. Keep the previous service revision off the new layout.

Keep the private signing key backed up securely. Use distinct keys for production and testing. The signature authenticates content. Restrict writes to trusted publishers to prevent restoration of an older signed index. The runtime service account uses only `datastore.entities.get` on the default database. This role permits individual document reads throughout that database. The publisher needs get, create and update permissions, plus delete permission to retire obsolete shared parts when the ZIP shrinks. Only the public verification key goes to Cloud Run. See [Firestore IAM permissions](https://cloud.google.com/firestore/docs/security/iam) and [Cloud Run developer authentication](https://cloud.google.com/run/docs/authenticating/developers).

The compact project uses format 27. The publisher and reader check each file
before extraction. Each file may expand to at most 16 MiB and at most 64 times
its compressed size. There is no fixed limit on the sum of unpacked file sizes.
The ZIP remains limited to 4 MiB, and each stored part or signed index to
900 KiB. A theorem request still extracts only its dependencies. User
submissions remain temporary and subject to their own limits.

## Local checks

From the repository root, use a Python 3.12 environment with the optional dependencies. Set VENTICORN_CHECKER and VENTICORN_REPLAY to the checker and replay helper built for this host. To exercise the cloud search worker, build the checker with `cargo build --locked --release -p venticorn --features cloud-search --bin venticorn` and set `VENTICORN_CANDIDATE` to its absolute path. Leave the variable unset for ordinary full-source search. A configured worker failure stops the request.

```sh
python3 -m pip install -r cloud/requirements.txt
python3 -B tests/proof_server_test.py
python3 -B -m unittest discover -s tests -p proof_extended_test.py
python3 -B -m unittest discover -s tests -p proof_reuse_test.py
curl --fail http://127.0.0.1:8080/v1/library.zip -o library.zip
curl --fail http://127.0.0.1:8080/v1/library -o live.json
python3 -c 'import json; print(json.dumps({k:v for k,v in json.load(open("live.json")).items() if k not in ("extended","topics","topic_count")}))' > catalog.json
export VENTICORN_TEST_CATALOG="$PWD/catalog.json"
export VENTICORN_TEST_ZIP="$PWD/library.zip"
python3 -B -m unittest discover -s tests -p proof_replacement_test.py
python3 -B tests/proof_library_test.py
python3 -B -m unittest discover -s tests -p 'proof_compact_test.py'
python3 -B -m unittest discover -s tests -p 'proof_plan_test.py'
python3 -B -m unittest discover -s tests -p 'proof_catalog_layout_test.py'
python3 -B tests/proof_submission_test.py
cargo test --release --locked -p venticorn-project --no-default-features --lib
cargo build --release --locked -p venticorn-project --no-default-features --bin venticorn-replay
```

Use an empty, disposable Firestore emulator for `demo-venticorn`. Set `FIRESTORE_EMULATOR_HOST` to its loopback address and port before running the library tests. The integration test modifies only the emulator and exercises concurrent publication and invalid signatures. Release tests require all three paths. If the library changes during download, fetch the catalog and archive again.

Run `python3 -B tests/proof_foundations_test.py` with a separate empty
emulator and the same checker. To test the first foundation publication,
point `VENTICORN_BASE_CATALOG` and `VENTICORN_BASE_ZIP` to the prior 52-topic
export and `VENTICORN_TEST_ZIP` to the shortened project with the two
new modules. This test changes only the emulator.

For an empty database only, initialize from a trusted catalog JSON and corresponding ZIP. Pass `--initialize catalog.json` to the publisher alongside the ZIP. Initialization requires exact agreement with the reviewed catalog. Subsequent additions discover the current catalog automatically.

## Deploy the service

Deploy only for runtime or configuration changes. Set `VENTICORN_CATALOG_KEY` to the signing key's 32-byte public key in hexadecimal. The staged build compiles both executables from the same source tree and locked dependencies. The main executable uses the learned scorer for fresh proof searches, handles submissions, and checks compact projects and generated certificates. The smaller `venticorn-replay` helper builds without default features and shares verified imports between large projects. The build checks that both programs start as the runtime user.

Stage from a clean checkout. The allowlist includes the Rust sources, embedded scoring models and the editor's starter library. The live proof catalog, signing credentials, publisher and local binaries stay out of the image. For local use, set `VENTICORN_REPLAY` to the absolute path of the built helper. Leaving it unset disables sharing between projects. The following commands incur cloud build and hosting costs.

```sh
context="$(mktemp -d)/runtime"
python3 cloud/prepare_context.py "$context"
gcloud run deploy venticorn-proofs --project=ventimath --region=us-central1 \
  --source="$context" --service-account=venticorn-proofs@ventimath.iam.gserviceaccount.com \
  --set-env-vars="VENTICORN_PROJECT=ventimath,VENTICORN_CATALOG_KEY=${VENTICORN_CATALOG_KEY:?}" --no-allow-unauthenticated --invoker-iam-check \
  --min=0 --max=1 --min-instances=0 --max-instances=1 \
  --cpu=4 --memory=5Gi --cpu-throttling --concurrency=4 --timeout=1080s \
  --no-traffic --tag=proof-check
```

After deployment, verify anonymous rejection, health, ZIP digest, the replay count and proof generation for each module. Only route traffic to deployments compatible with the live catalog and current public key.
