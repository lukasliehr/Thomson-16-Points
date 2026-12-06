#!/bin/bash
# usage (on the server, from the repository root ~/Extrapolation/N16):   bash setup/make-env.sh
#
# Builds the Python environment that every program and script of this project expects at ~/N16/env/py (the path is
# written into the scripts), from the exact list of conda-forge packages of the original environment
# (setup/env/conda-explicit-linux-64.txt: Python 3.12.16, numpy 2.5.5, scipy 1.18.1, clarabel 0.11.1, python-flint
# 0.8.0, gmpy2 2.3.2, numba 0.68.1, ...) plus the two SDPA wheels of setup/env/wheels (only an optional solver path of
# tbx.py uses them). Then puts the two reference configurations that some programs read into ~/N16/runs/.
# The original was made by setup/env/setup_env.sh.original (same packages, not pinned).
# Needs: Linux x86-64, curl, python3 (any), about 3 GB of disk. Touches nothing if ~/N16/env/py exists already.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
E=$HOME/N16/env
if [ -e "$E/py/bin/python" ]; then
  echo "$E/py exists already: not touched"
else
  mkdir -p "$E/bin"
  if [ ! -x "$E/bin/micromamba" ]; then
    curl -Ls https://micro.mamba.pm/api/micromamba/linux-64/latest -o "$E/mm.tar.bz2"
    python3 - "$E" <<'PY'
import sys, tarfile
with tarfile.open(sys.argv[1] + "/mm.tar.bz2", "r:bz2") as t:
    t.extract("bin/micromamba", path=sys.argv[1], filter="data")
PY
    chmod +x "$E/bin/micromamba"; rm -f "$E/mm.tar.bz2"
  fi
  export MAMBA_ROOT_PREFIX=$E/mamba
  "$E/bin/micromamba" create -y -q -p "$E/py" --file "$here/env/conda-explicit-linux-64.txt"
  "$E/py/bin/python" -m pip install -q --no-deps --no-index "$here"/env/wheels/*.whl
fi
mkdir -p "$HOME/N16/runs"
for f in saddle_S.npy stationary_low.npy; do
  if [ -e "$HOME/N16/runs/$f" ]; then
    cmp -s "$HOME/N16/runs/$f" "$here/external/N16-runs/$f" || echo "WARNING: ~/N16/runs/$f differs from setup/external/N16-runs/$f"
  else
    cp "$here/external/N16-runs/$f" "$HOME/N16/runs/"
  fi
done
"$E/py/bin/python" - <<'PY'
import sys, numpy, scipy, clarabel, flint, gmpy2, numba
print("python", sys.version.split()[0], "| numpy", numpy.__version__, "| scipy", scipy.__version__, "| clarabel", clarabel.__version__,
      "| python-flint", flint.__version__, "| gmpy2", gmpy2.version(), "| numba", numba.__version__)
print("expected: python 3.12.16 | numpy 2.5.5 | scipy 1.18.1 | clarabel 0.11.1 | python-flint 0.8.0 | gmpy2 2.3.2 | numba 0.68.1")
PY
