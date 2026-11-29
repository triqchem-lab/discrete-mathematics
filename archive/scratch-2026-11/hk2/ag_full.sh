#!/bin/bash
# 完整打印本模块内第一个 error 之后的 N 行（默认 70）。用法: bash ag_full.sh <模块路径> [N]
F="$1"; N="${2:-70}"
B=$(basename "$F")
OUT=$(perl -e 'alarm 1500; exec @ARGV' ~/.local/bin/agda -i src -i /tmp/hk2/chk "$F" 2>&1); RC=$?
echo "$OUT" | awk -v b="$B" -v n="$N" '{ buf[NR] = $0 } END { shown = 0; for (i = 1; i <= NR; i++) { if (shown < 3 && index(buf[i], b) > 0 && index(buf[i], "error") > 0) { for (j = i; j <= i + n && j <= NR; j++) print buf[j]; print "----"; shown++ } } }'
echo "agda exit=$RC ($B)"
