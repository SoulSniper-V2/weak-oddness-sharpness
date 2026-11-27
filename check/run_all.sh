#!/bin/bash
set -euo pipefail

cd "$(dirname "$0")"

if ! command -v uv >/dev/null 2>&1; then
    echo "error: uv is required; see https://docs.astral.sh/uv/" >&2
    exit 127
fi

{
    echo "snark weak-oddness/sharpness verification bundle"
    echo "date: $(date -u +'%Y-%m-%dT%H:%M:%SZ')"
    echo "uv: $(uv --version)"
    echo

    echo "== 1/4 verify_sharpness.py =="
    uv run --python 3.14 --with 'networkx==3.7' python verify_sharpness.py
    echo

    echo "== 2/4 check_realizability.py =="
    uv run --python 3.14 --with 'networkx==3.7' --with 'python-sat==1.9.dev25' python check_realizability.py
    echo

    echo "== 3/4 verify_family.py =="
    uv run --python 3.14 --with 'dratify==0.1.11' python verify_family.py
    echo

    echo "== 4/4 witness/check_witnesses.py =="
    uv run --python 3.14 --with 'python-sat==1.9.dev25' python ../witness/check_witnesses.py
    echo

    echo "RUN_ALL OK"
} 2>&1 | tee run_all.out
