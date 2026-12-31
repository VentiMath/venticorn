<!-- Modified for Venticorn. -->
# VentiCorn

VentiCorn is an automated theorem prover for the Acorn language.
It reads `.ac` files, searches for proofs, and checks saved proof certificates.
The upstream projects are [Acorn](https://github.com/acornprover/acorn) for the prover
and [AcornLib](https://github.com/acornprover/acornlib) for the mathematics library.

## Build from source

Use a recent stable Rust toolchain with Cargo. **v0.3.0** is the version in development.

```sh
git clone https://github.com/VentiMath/venticorn.git
cd venticorn
cargo build --locked --release --bin venticorn
```

## Verify a first theorem

Create a small Acorn project from the repository root. The first command that runs
VentiCorn finds a proof. The second checks the saved certificate.

```sh
project="$(mktemp -d)"
mkdir "$project/src"
printf 'project_format_version = 27\n' > "$project/acorn.toml"
printf 'theorem identity(value: Bool) { value = value }\n' > "$project/src/hello.ac"
./target/release/venticorn verify --lib "$project" hello
./target/release/venticorn check --lib "$project" --strict
```

Both commands should report `1/1 OK`. The check should report `0 searches performed`.

## Choose a library and use the CLI

For an existing format 27 project, point `--lib` at the directory containing
`acorn.toml`, `src/`, and the saved certificates. Use `check` to replay proofs or
`verify --force-search --read-only` to try fresh proof search without changing the project.

```sh
./target/release/venticorn check --lib "$project" --strict -j 4 --timing
./target/release/venticorn verify --lib "$project" --force-search --read-only
```

The [project engine](crates/project/README.md) handles format 27 on the command line.
The editor uses the original library engine and ships with a [smaller library](vscode/extension/acornlib).
Its core comes from a [pinned revision of VentiCornLib](venticornlib.lock.json).

## Run a private proof service

The optional [Cloud Run service](cloud/README.md) reads a live Acorn catalog
from Firestore. A publisher can add verified theorems without redeploying the service. It accepts a new Acorn theorem, checks a proof outline with
shallow search, or replays the saved certificates.
The local CLI works offline without the service.

## Run the VS Code extension from source

Install Node.js with npm and VS Code 1.82 or later. From the repository root, run

```sh
npm --prefix vscode/extension ci
npm --prefix vscode/assistant ci
code .
```

Select **Launch Extension Host** and press **F5**. This builds and starts the
local server. In the new window, save a theorem in `hello.ac` and place the
cursor on it to inspect the proof in the [Assistant](vscode/extension/README.md).

## Development

Run `bash scripts/check.sh` with Rust, Node.js, npm, and Python 3.11 or later.
It tests both scorers, the language server, and the editor locally.

- [Development guide](docs/guide.md) covers language examples, library selection, and profiling.
- [CLI](src/bin/venticorn.rs), [language server](src/server.rs), and [editor](vscode/extension) are the main entry points.
- [Scoring models](files/models/README.md) and [training tools](python/README.md) describe proof search.
- [Release guide](RELEASE.md) covers packaging and publishing.

VentiCorn is derived from Acorn under the
[Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.
