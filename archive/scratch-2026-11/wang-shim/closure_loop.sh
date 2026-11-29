#!/bin/bash
# 迭代收敛: 全量重走闭包(修复早退 bug) → bazel fetch → 解析缺失模块 → 补 → 循环。
LOG=/tmp/closure_loop.log
REG=/tmp/bcr-mirror-full
DIST=/tmp/distdir
cd /tmp/wang-tensor-rank || exit 1
echo "=== closure loop start $(date) ===" > $LOG

# 0) 全量重走(对已镜像的每个模块递归其依赖)
python3 -I - <<'PYEOF' >> $LOG 2>&1
import os, runpy, sys
reg = '/tmp/bcr-mirror-full/modules'
mods = []
for n in sorted(os.listdir(reg)):
    nd = os.path.join(reg, n)
    if not os.path.isdir(nd):
        continue
    for v in sorted(os.listdir(nd)):
        if os.path.exists(os.path.join(nd, v, 'MODULE.bazel')):
            mods.append(f'{n}@{v}')
print('rewalk from', len(mods), 'mirrored module versions', flush=True)
sys.argv = ['bcr_add_module.py', '/tmp/bcr-mirror-full', '/tmp/distdir'] + mods
runpy.run_path('/tmp/wang-shim/bcr_add_module.py', run_name='__main__')
PYEOF
echo "=== [0] rewalk done $(date) ===" >> $LOG

for i in $(seq 1 30); do
  OUT=$(~/tools/bin/bazelisk fetch --registry=file://$REG --distdir=$DIST \
        //verifier:verifier_main //verifier:verifier_test \
        //problems/matrix:fq_matrix_test //problems/matrix:symmetry_test 2>&1)
  if [ $? -eq 0 ]; then echo "=== FETCH OK at iteration $i $(date) ===" >> $LOG; echo "$OUT" | tail -3 >> $LOG; exit 0; fi
  echo "--- iteration $i ---" >> $LOG
  echo "$OUT" | grep -E "ERROR|not found|FAIL" | head -4 >> $LOG
  MISSING=$(echo "$OUT" | grep -oE "modules/[A-Za-z0-9_.+-]+/[^/]+/MODULE\.bazel" | sed 's|modules/||; s|/MODULE.bazel||' | awk -F/ '{print $1"@"$2}' | sort -u)
  if [ -z "$MISSING" ]; then echo "$OUT" | tail -15 >> $LOG; echo "=== NON-REGISTRY FAILURE ===" >> $LOG; exit 2; fi
  echo "missing: $MISSING" >> $LOG
  python3 -I /tmp/wang-shim/bcr_add_module.py $REG $DIST $MISSING >> $LOG 2>&1
done
echo "=== NOT CONVERGED after 30 iterations ===" >> $LOG
exit 3
