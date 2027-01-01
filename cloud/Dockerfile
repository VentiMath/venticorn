FROM python:3.12-slim@sha256:df5f432ededef71dda688441d1e57f631b2427541ac6cce5cf65da41745d3f76
WORKDIR /srv
ENV PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1
COPY requirements.txt .
RUN python -m pip install --no-cache-dir -r requirements.txt
COPY venticorn-v0.3.0-linux-x64 /usr/local/bin/venticorn
RUN echo '97746866f3084f0e17046d98969a13f2c1e0c88751b68067602eba46b1ce0213  /usr/local/bin/venticorn' | sha256sum --check - \
    && chmod 0555 /usr/local/bin/venticorn \
    && test "$(venticorn --version)" = 0.3.0
COPY __init__.py proof_library.py server.py submission.py catalog.py extended.py ./cloud/
USER 65532:65532
CMD ["sh", "-c", "exec gunicorn --bind 0.0.0.0:${PORT:-8080} --workers 1 --threads 2 --timeout 1080 'cloud.server:create_app()'"]
