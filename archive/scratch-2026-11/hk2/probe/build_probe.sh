#!/bin/bash
# 构建探针件 orbit_lookup（与 engineering/wang_f3ext/build.sh 同一套旗标和垫片）。
# 编译器输出写日志, 退出码直接取编译器的（不经管道）。
set -u
cd /Users/zesheng/work/discrete-mathematics || exit 2
SHIM=$PWD/engineering/wang_f3ext/shim
REPO=${WANG_REPO:-/tmp/wang-tensor-rank}
CXX=${CXX:-/opt/homebrew/opt/llvm/bin/clang++}
[ -x "$CXX" ] || CXX=$(command -v clang++)
LOG=/tmp/hk2/probe/build.log
"$CXX" -std=c++23 -O3 -march=native -DNDEBUG -w \
  -I"$SHIM" -I"$REPO" -I/tmp/hk2/probe \
  -DCP_MATRIX -DCP_P=3 -DCP_M=1 -DCP_N0=3 -DCP_N1=3 -DCP_N2=3 \
  "$REPO/core/backtracking_proof.cc" "$REPO/core/dynamic_matrix.cc" \
  /tmp/hk2/probe/orbit_lookup_main.cc -o /tmp/hk2/probe/orbit_lookup -lz -pthread > "$LOG" 2>&1
rc=$?
echo "compiler exit=$rc"; head -30 "$LOG"
[ $rc -eq 0 ] && ls -la /tmp/hk2/probe/orbit_lookup | awk '{print "binary bytes:", $5}'
exit $rc
