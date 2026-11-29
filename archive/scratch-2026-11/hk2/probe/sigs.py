#!/usr/bin/env python3
"""打印 Agda 模块的顶层声明（类型签名与定义），跳过 import / open / 注释。
用法: python3 sigs.py <模块.agda> [最多行数]
"""
import sys

for path in sys.argv[1:]:
    lines = open(path, encoding='utf-8').read().split('\n')
    print('################ %s (%d 行)' % (path, len(lines)))
    shown = 0
    in_block_comment = False
    for i, l in enumerate(lines, 1):
        s = l.strip()
        if s.startswith('{-'):
            in_block_comment = True
        if in_block_comment:
            if '-}' in s:
                in_block_comment = False
            continue
        if not l or l[0] in ' \t-':
            continue
        if s.startswith(('module ', 'open ', 'import ', '{-#', 'private', 'infix', 'mutual', 'record', 'data', 'field', 'abstract', 'instance', 'where', ')', ')', '}')) or s.endswith(' where'):
            continue
        if ' : ' in l or l.rstrip().endswith(' :') or (' = ' in l and not s.startswith('--')) or s.startswith(('private',)):
            print('%5d  %s' % (i, l[:200]))
            shown += 1
    print('        (%d 条顶层声明)' % shown)
