#!/usr/bin/env bash
# Numerical proposal only. Run on GCP after the separate readiness audit.
set -euo pipefail
cd /home/lukasliehr/General_N_20260920
task_base=cases/N16/work/research-20260920/cap76-top3-psd6-20260923
task_input=${task_base}/combined-cut80-cross-D15-cap76-top3-psd6.pkl
task_output=${task_base}/native-cap76-top3-psd6-D15
test "$#" -eq 1
test ! -e "${task_output}.launch.txt"
test ! -e "${task_output}.pkl"
/home/lukasliehr/Thomson_N10/.venv/bin/python - "${task_input}" "$1" > "${task_output}.launch.txt" <<'PY'
import datetime, hashlib, json, pathlib, sys
sha = lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
input_path = pathlib.Path(sys.argv[1])
report_path = pathlib.Path(str(input_path)+'.report.json')
audit_path = input_path.parent/'native-readiness-20260923.json'
assert sha(input_path) == '2b04e8c1bacd131f8d2cb31dbec2a371d6af69394c945b934a0cf404cd16d34d'
assert sha(report_path) == '10e4f227552fd442fe6693041c43e4036ae29eee6d0ab78087b2c85f0c5fa782'
assert sha(audit_path) == sys.argv[2]
audit = json.loads(audit_path.read_text())
assert audit['ready_for_native_review']
assert audit['input_sha256'] == sha(input_path)
assert audit['transform_array_sha256'] == '81e3994426010b98a93ae24bcfddf10c6b340e65f0705510952af6cccf589765'
for path in (report_path, audit_path):
    report = json.loads(path.read_text())
    for source, digest in report['source_sha256'].items():
        assert sha(source) == digest, source
assert sha('numerics/resolve_stationary_frozen_20260923.py') == 'f6c0f54189b899916c5717d1842b7c934de7bfd061fde3f71d0edcea826cf2e8'
available = int(next(line.split()[1] for line in pathlib.Path('/proc/meminfo').read_text().splitlines()
                     if line.startswith('MemAvailable:')))*1024
assert available >= 16*1024**3, available
for path in (input_path, report_path, audit_path,
             pathlib.Path('numerics/resolve_stationary_frozen_20260923.py'),
             pathlib.Path('numerics/native_result_io.py')):
    print(sha(path), path)
print('launch_utc', datetime.datetime.now(datetime.timezone.utc).isoformat())
print('6 native threads; 1 BLAS/MKL/OMP/NUMEXPR preparation thread; 14 GiB address space; 1500-second bound')
print('raw rows; RHS scale 1; scalar normalization; 65 iterations; tolerance 1e-11')
PY
nohup /bin/bash -c '
set +e
ulimit -v 14680064
cd /home/lukasliehr/General_N_20260920
timeout --signal=TERM --kill-after=10s 1500s env OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONPATH=cases/N32/work/research-20260920/sdpa-double:numerics:cases/N16/experiments \
  /usr/bin/time -v /home/lukasliehr/Thomson_N10/.venv/bin/python numerics/resolve_stationary_frozen_20260923.py \
  cases/N16/work/research-20260920/cap76-top3-psd6-20260923/combined-cut80-cross-D15-cap76-top3-psd6.pkl \
  cases/N16/work/research-20260920/cap76-top3-psd6-20260923/native-cap76-top3-psd6-D15.pkl \
  --threads 6 --expected-transform-sha256 81e3994426010b98a93ae24bcfddf10c6b340e65f0705510952af6cccf589765 --tolerance 1e-11 --max-iterations 65 --rhs-scale 1 --normalize-scalars --thin-result --release-input \
  > cases/N16/work/research-20260920/cap76-top3-psd6-20260923/native-cap76-top3-psd6-D15.log 2>&1
task_code=$?
printf "%s\n" "${task_code}" > cases/N16/work/research-20260920/cap76-top3-psd6-20260923/native-cap76-top3-psd6-D15.exit
exit "${task_code}"
' </dev/null >/dev/null 2>&1 &
task_pid=$!
printf 'launcher_pid %s\n' "${task_pid}" >> "${task_output}.launch.txt"
printf 'launcher_pid %s\n' "${task_pid}"
