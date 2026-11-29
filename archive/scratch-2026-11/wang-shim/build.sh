#!/bin/bash
# 手工构建 Wang 框架(Homebrew clang++ + 垫片, 不依赖 bazel/Xcode)。
# 用法: build.sh <P> <目标: verifier|enumerator|lower> <输出二进制>
set -e
P=$1; WHAT=$2; OUT=$3
REPO=/tmp/wang-tensor-rank
SHIM=/tmp/wang-shim/full
CXX=/opt/homebrew/opt/llvm/bin/clang++
DEFS="-DCP_MATRIX -DCP_P=$P -DCP_M=1 -DCP_N0=3 -DCP_N1=3 -DCP_N2=3"
cd "$REPO"
case "$WHAT" in
  verifier)   MAIN=verifier/verifier_main.cc ;;
  enumerator) MAIN=search/orbit_enumerator_main.cc ;;
  lower)      MAIN=search/rank_lower_bound_main.cc ;;
  *) echo "unknown target $WHAT"; exit 2 ;;
esac
COMMON="$CXX -std=c++23 -O3 -march=native -DNDEBUG -w -I$SHIM -I. -DBOOST_IOSTREAMS_SHIM=1"
if [ -n "$SHIM_PGO" ]; then
  $COMMON -fprofile-generate $DEFS core/backtracking_proof.cc core/dynamic_matrix.cc "$MAIN" -o "$OUT" -lz -pthread
else
  $COMMON $DEFS core/backtracking_proof.cc core/dynamic_matrix.cc "$MAIN" -o "$OUT" -lz -pthread
fi
echo "built $OUT ($WHAT, P=$P)"
