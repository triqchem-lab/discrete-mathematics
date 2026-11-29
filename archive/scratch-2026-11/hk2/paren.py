"""括号自检: 逐行累计括号平衡; 顶层声明起始行(行首非空白、不是注释/pragma/关键字续行)处必须为 0。
不用 split('--')(会切 pragma 行): 跳过 {-# 行, 其余行从第一个 -- 处截断。"""
import sys
KEYS = ('where', '... |', 'in ', 'let ', 'record', '{ ra', '; ', 'open import', 'module ', '  ')
for path in sys.argv[1:]:
    bal = 0
    bad = 0
    for n, raw in enumerate(open(path, encoding='utf-8').read().split('\n'), 1):
        line = raw.rstrip()
        s = line.strip()
        if not s.startswith('{-#'):
            cut = line.find('--')
            if cut >= 0:
                line = line[:cut]
        start_top = (raw[:1] not in ('', ' ', '-') and not s.startswith('{-#')
                     and not s.startswith(KEYS))
        if start_top and bal != 0:
            print("%s:%d: 顶层声明起始处括号平衡 = %+d" % (path, n, bal))
            bad += 1
        bal += line.count('(') - line.count(')')
    if bal != 0:
        print("%s: 文件末尾括号平衡 = %+d" % (path, bal))
        bad += 1
    print("%s: %s" % (path, "括号平衡 OK" if bad == 0 else "发现 %d 处问题" % bad))
    sys.exit(1 if bad else 0)
