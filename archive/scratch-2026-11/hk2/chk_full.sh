#!/bin/bash
# 编译一个检查件, 完整打印其 error 之后的 N 行, 并单独报告 agda 的退出码。用法: bash chk_full.sh <检查件路径> [N]
C="$1"; N="${2:-40}"
cd /Users/zesheng/work/discrete-mathematics || exit 2
OUT=$(perl -e 'alarm 2400; exec @ARGV' ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks "$C" 2>&1); RC=$?
B=$(basename "$C")
echo "$OUT" | awk -v b="$B" -v n="$N" '{ buf[NR] = $0 } END { shown = 0; for (i = 1; i <= NR; i++) { if (shown < 3 && index(buf[i], b) > 0 && index(buf[i], "error") > 0) { for (j = i; j <= i + n && j <= NR; j++) print buf[j]; print "----"; shown++ } } }'
echo "agda exit=$RC ($B)"
