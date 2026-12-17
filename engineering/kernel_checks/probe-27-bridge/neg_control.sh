#!/bin/bash
# Reach27 / MatrixEnum27 / PlaneEig27 / Rel27Algebra / Orbit11 / TransInv27 / FrobInv27 / Reflection27 / Group81 / F27Copies / F27Span / F27Gen / F27SpanEq / F27Reps / Mat3Ring 的负控制：每份 neg/Neg*.agda 断言一个错误的数值或错误的引理（或命题层的一个错误见证），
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
           NegAlgebraOrder NegAlgebraAbsorb NegAlgebraUnit \
           NegOrbit11Missing NegOrbit11Twice \
           NegTransInvClassify NegSubShift \
           NegFrobInvSingle NegFrobInvClassify \
           NegReflectionFixedCount NegReflectionTrich NegReflectionStep \
           NegGroup81OrbitStates NegGroup81OrbitCells \
           NegF27CopiesCount NegF27ScalarNoEig NegF27ScalarDistinct NegF27TransposeInCopy \
           NegF27SpanTransposeMember NegF27SpanInvZero \
           NegF27GenNoHyp NegF27GenTransposeRep \
           NegF27SpanEqNoHyp NegF27SpanEqScalarInj NegF27SpanEqTransposeIn \
           NegF27RepsClassifyI NegF27RepsSepSelf NegF27RepsIdxWrong NegF27RepsScalarNoEig \
           NegMat3RingAssocSwap NegMat3RingAdjNoTranspose \
           NegMat3RingKerIdentity NegMat3RingZeroInv \
           NegPlaneCanonUniNeedsCanon NegPlaneCanonGoodSingular \
           NegPlaneCanonExNeedsNonscalar NegPlaneCanonIndepOneSided \
           NegPlaneTransportActNeedsInvertible NegPlaneTransportExNeedsInvertible \
           NegPlaneWithINeedsGood NegPlaneOrbitsNeedsZr NegPlaneOrbitsNeedsNrm NegPlaneOrbitsNeedsDet \
           NegPlaneOrbitsCopyZRa \
  NegNrmCount5617 \
  NegSameOrbitTamperZ \
  NegSameOrbitTamperBasis \
  NegSameOrbitHalfShift \
  NegSurjTamperY \
  NegSurjWrongK \
  NegSurjScaleZero \
  NegBijZeroImage \
  NegBijSumConst \
  NegBijCountTamper; do
  log="$LOGS/$f.log"
  "$AGDA" --no-write-interfaces -i "$ROOT/src" -i "$HERE/neg" "$HERE/neg/$f.agda" > "$log" 2>&1
  rc=$?
  if [ "$rc" -eq 42 ] && rg -q "\[UnequalTerms\]" "$log"; then
    # OK 行里带上两个计数：报错个数（判据是恰好 1 个）与 NotInScope 个数（须为 0；日志在退出时会被删掉，只在这里留读数）
    echo "OK   $f  rc=$rc  [UnequalTerms]×$(rg -c '\[UnequalTerms\]' "$log")  NotInScope=$(rg -c 'NotInScope' "$log" || echo 0)"
  else
    echo "FAIL $f  rc=$rc"; tail -n 8 "$log"; fail=1
  fi
done
if [ "$fail" -eq 0 ]; then echo "NEG_CONTROLS_ALL_REJECTED"; else echo "NEG_CONTROLS_BROKEN"; fi
exit "$fail"
