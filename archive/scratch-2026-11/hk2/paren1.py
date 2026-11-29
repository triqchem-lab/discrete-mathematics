"""打印指定文件各行末的累计括号平衡(只打印平衡不为 0 的连续段的起止与中间每行)。"""
import sys
path = sys.argv[1]
bal = 0
for n, raw in enumerate(open(path, encoding='utf-8').read().split('\n'), 1):
    line = raw.rstrip(); s = line.strip()
    if not s.startswith('{-#'):
        cut = line.find('--')
        if cut >= 0:
            line = line[:cut]
    bal += line.count('(') - line.count(')')
    if bal != 0 and n >= int(sys.argv[2]) and n <= int(sys.argv[3]):
        print("%4d %+d | %s" % (n, bal, raw[:110]))
