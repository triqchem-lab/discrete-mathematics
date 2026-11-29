#!/bin/bash
# 用法: probe.sh ProbeA [秒] —— 编译探针文件, 打印耗时与结果
P="$1"; T="${2:-900}"
S=$(date +%s)
OUT=$(perl -e 'alarm '"$T"'; exec @ARGV' ~/.local/bin/agda -i src -i /tmp/hk2/chk /tmp/hk2/chk/Sovereign/Algebra/LinearAlgebra/$P.agda 2>&1); RC=$?
E=$(date +%s)
echo "$OUT" | head -40 | cut -c1-400
echo "probe $P: exit=$RC, 用时 $((E-S)) 秒"
