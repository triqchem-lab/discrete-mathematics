#!/bin/bash
# 编译一个库内模块: 先括号自检, 再只打印本模块内的 error / warning 与退出码。
F="$1"; shift
python3 -I /tmp/hk2/paren2.py "$F" | tail -3
OUT=$(~/.local/bin/agda -i src -i /tmp/hk2/chk "$@" "$F" 2>&1); RC=$?
B=$(basename "$F")
echo "$OUT" | awk -v b="$B" '
  { buf[NR] = $0 }
  END {
    for (i = 1; i <= NR; i++) {
      if (index(buf[i], b) > 0 && (index(buf[i], "error") > 0)) { for (j = i; j <= (i < NR ? i + 9 : NR) && j <= NR; j++) print buf[j]; print "----" }
      else if (index(buf[i], b) > 0 && index(buf[i], "warning") > 0) { print buf[i]; if (i < NR) print "   " buf[i+1] }
    }
  }'
echo "agda exit=$RC ($B)"
