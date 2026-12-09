# FloodLean Verification Gate Container Blueprint (Lean v4.36.0 + bubblewrap)
# Build: docker build -f gate/runners/Dockerfile -t floodlean-gate:v4.36.0 .
FROM debian:bookworm-slim

LABEL org.opencontainers.image.title="FloodLean Verification Gate" \
      org.opencontainers.image.description="Lean v4.36.0 + bubblewrap clean-room verification environment for FloodLean domains" \
      org.opencontainers.image.licenses="MIT"

ENV DEBIAN_FRONTEND=noninteractive \
    ELAN_HOME=/opt/elan \
    PATH="/opt/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
    LC_ALL=C.UTF-8 \
    LANG=C.UTF-8

RUN apt-get update && apt-get install -y --no-install-recommends \
      git \
      curl \
      ca-certificates \
      zstd \
      bubblewrap \
      python3 \
      squashfs-tools \
      build-essential \
      rsync \
      time \
      procps \
      xz-utils \
      tar \
      gzip \
    && rm -rf /var/lib/apt/lists/*

RUN mkdir -p "${ELAN_HOME}" \
    && curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
       | sh -s -- -y --no-modify-path --default-toolchain leanprover/lean4:v4.36.0 \
    && elan --version \
    && lean --version \
    && lake --version \
    && bwrap --version \
    && chmod -R a+rX "${ELAN_HOME}"

WORKDIR /workspace
ENTRYPOINT ["/bin/bash"]
