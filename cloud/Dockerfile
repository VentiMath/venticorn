FROM rust:1.86.0-slim-bookworm AS replay-builder
WORKDIR /build
COPY Cargo.toml Cargo.lock ./
# The root package has explicit binary targets. Only their empty stubs are staged.
COPY src/bin/ ./src/bin/
COPY crates/project/ ./crates/project/
RUN cargo build --locked --release -p venticorn-project --no-default-features --bin venticorn-replay \
    && strip target/release/venticorn-replay

FROM python:3.12-slim@sha256:df5f432ededef71dda688441d1e57f631b2427541ac6cce5cf65da41745d3f76
WORKDIR /srv
ENV PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1
COPY requirements.txt .
RUN python -m pip install --no-cache-dir -r requirements.txt
COPY venticorn-v0.3.0-linux-x64 /usr/local/bin/venticorn
RUN echo '97746866f3084f0e17046d98969a13f2c1e0c88751b68067602eba46b1ce0213  /usr/local/bin/venticorn' | sha256sum --check - \
    && chmod 0555 /usr/local/bin/venticorn \
    && test "$(venticorn --version)" = 0.3.0
COPY --from=replay-builder /build/target/release/venticorn-replay /usr/local/bin/venticorn-replay
ENV VENTICORN_REPLAY=/usr/local/bin/venticorn-replay
COPY __init__.py proof_library.py server.py submission.py catalog.py extended.py reuse.py ./cloud/
USER 65532:65532
CMD ["sh", "-c", "exec gunicorn --bind 0.0.0.0:${PORT:-8080} --workers 1 --threads 2 --timeout 1080 'cloud.server:create_app()'"]
