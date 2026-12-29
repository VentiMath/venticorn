#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/version.py >/dev/null
exec python3 scripts/publish.py "$@"
