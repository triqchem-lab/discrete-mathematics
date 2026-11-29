#!/bin/bash
# 编译检查件并只显示它自身的报错。用法: chk.sh <检查件名>
C="$1"
cd /Users/zesheng/work/discrete-mathematics || exit 2
~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/$C.agda > /tmp/hk2/probe-rank3/ft8/$C.log 2>&1
rc=$?
echo "$C exit=$rc 自身警告/错误行数 $(python3 -I -c "
import re,sys
s=open('/tmp/hk2/probe-rank3/ft8/$C.log',encoding='utf-8').read()
print(len(re.findall(r'$C\.agda:\d[\d.-]*: (?:warning|error)', s)))")"
python3 -I -c "
import re
s=open('/tmp/hk2/probe-rank3/ft8/$C.log',encoding='utf-8').read()
for m in re.finditer(r'$C\.agda:\d[\d.-]*: (?:warning|error)', s):
    print(s[m.start():m.start()+900]); print('----')
" | head -60
