#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

if command -v python3 >/dev/null 2>&1; then
    PY_CMD="python3"
elif command -v python >/dev/null 2>&1 && python -c "import sys; assert sys.version_info.major >= 3" >/dev/null 2>&1; then
    PY_CMD="python"
else
    echo "ERROR: Python 3 is required." >&2
    echo "  macOS:         brew install python3" >&2
    echo "  Debian/Ubuntu: sudo apt update && sudo apt install -y python3" >&2
    exit 1
fi

"$PY_CMD" "./reproduce.py" --install --pause "$@"
