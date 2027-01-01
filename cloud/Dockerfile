FROM rust:1.86.0-slim-bookworm AS builder
WORKDIR /build
RUN apt-get update && apt-get install -y --no-install-recommends g++ ca-certificates \
    && rm -rf /var/lib/apt/lists/*
COPY Cargo.toml Cargo.lock build.rs ./
COPY src/ ./src/
COPY crates/project/ ./crates/project/
COPY files/models/ ./files/models/
COPY vscode/extension/acornlib/ ./vscode/extension/acornlib/
# Fresh search needs the learned scorer. Only the replay helper omits it.
RUN cargo build --locked --release -p venticorn --features cloud-search --bin venticorn \
    && cargo build --locked --release -p venticorn-project --no-default-features --bin venticorn-replay \
    && strip target/release/venticorn target/release/venticorn-replay \
    && target/release/venticorn --version > /build/prover-version

FROM python:3.12-slim@sha256:df5f432ededef71dda688441d1e57f631b2427541ac6cce5cf65da41745d3f76
WORKDIR /srv
ENV PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1
COPY requirements.txt .
RUN apt-get update && apt-get install -y --no-install-recommends libstdc++6 \
    && rm -rf /var/lib/apt/lists/* \
    && python -m pip install --no-cache-dir -r requirements.txt
COPY --from=builder /build/target/release/venticorn /usr/local/bin/venticorn
COPY --from=builder /build/target/release/venticorn-replay /usr/local/bin/venticorn-replay
COPY --from=builder /build/prover-version /srv/prover-version
ENV VENTICORN_REPLAY=/usr/local/bin/venticorn-replay VENTICORN_CANDIDATE=/usr/local/bin/venticorn
COPY __init__.py proof_library.py server.py submission.py catalog.py compact.py dependency_plan.py extended.py reuse.py ./cloud/
USER 65532:65532
RUN test "$(venticorn --version)" = "$(cat /srv/prover-version)" && venticorn-replay serve </dev/null
CMD ["sh", "-c", "exec gunicorn --bind 0.0.0.0:${PORT:-8080} --workers 1 --threads 2 --timeout 1080 'cloud.server:create_app()'"]
