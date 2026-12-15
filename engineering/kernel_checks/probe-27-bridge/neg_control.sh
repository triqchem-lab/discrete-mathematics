#!/bin/bash
# Reach27 / MatrixEnum27 / PlaneEig27 / Rel27Algebra 的负控制：每份 neg/Neg*.agda 断言一个错误的数值或错误的引理，
# 内核必须以 [UnequalTerms] 拒绝。只看 exit=42 不算数——2026-12-15 实测两种假阳性：
#   · 漏 import refl：同样 exit=42，原因是 NotInScope；
#   · 不把 neg/ 加进 -i：原因是 ModuleNameDoesntMatchFileName（仓库里 sovereign.agda-lib 自动生效）。
# 所以这里同时核对报错内容。
# 用法：bash engineering/kernel_checks/probe-27-bridge/neg_control.sh [AGDA]
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
AGDA="${1:-${SOVEREIGN_AGDA:-$HOME/.local/bin/agda}}"
LOGS="$(mktemp -d)"
trap 'rm -rf "$LOGS"' EXIT
fail=0
for f in NegEnum NegPlane NegBridge NegReach NegDiff NegEigCount NegEigWrongN11 \
           NegAlgebraOrder NegAlgebraAbsorb NegAlgebraUnit; do
  log="$LOGS/$f.log"
  "$AGDA" --no-write-interfaces -i "$ROOT/src" -i "$HERE/neg" "$HERE/neg/$f.agda" > "$log" 2>&1
  rc=$?
  if [ "$rc" -eq 42 ] && rg -q "\[UnequalTerms\]" "$log"; then
    echo "OK   $f  rc=$rc  $(rg -o '\[UnequalTerms\]' "$log" | head -1)"
  else
    echo "FAIL $f  rc=$rc"; tail -n 8 "$log"; fail=1
  fi
done
if [ "$fail" -eq 0 ]; then echo "NEG_CONTROLS_ALL_REJECTED"; else echo "NEG_CONTROLS_BROKEN"; fi
exit "$fail"
