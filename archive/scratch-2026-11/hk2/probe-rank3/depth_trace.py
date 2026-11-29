#!/usr/bin/env python3
# 逐行追踪括号深度: python3 depth_trace.py 文件 起始行 结束行
import sys

p, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
L = open(p, encoding='utf-8').read().split('\n')
d = 0
for i in range(a - 1, min(b, len(L))):
    line = L[i]
    body = line.split('--')[0]
    d0 = d
    d += body.count('(') - body.count(')')
    flag = '  <<<' if d < 0 else ''
    print('%4d  d %2d→%2d  %s%s' % (i + 1, d0, d, line[:150], flag))
