"""按顶层声明分段报告括号平衡。"""
import sys
KEYS = ('where', '... |', 'in ', 'let ', 'record', '{ ra', '; ', 'open import', 'module ', '  ')
for path in sys.argv[1:]:
    lines = open(path, encoding='utf-8').read().split('\n')
    def bal(line):
        s = line.strip()
        if s.startswith('{-#'):
            return 0
        cut = line.find('--')
        if cut >= 0:
            line = line[:cut]
        return line.count('(') - line.count(')')
    starts = [n for n, raw in enumerate(lines, 1)
              if raw[:1] not in ('', ' ', '-') and not raw.strip().startswith('{-#')
              and not raw.strip().startswith(KEYS)]
    starts.append(len(lines) + 1)
    bad = 0
    for a, b in zip(starts, starts[1:]):
        tot = sum(bal(l) for l in lines[a-1:b-1])
        if tot != 0:
            print("%s:%d: 声明「%s」到下一声明前括号平衡 %+d" % (path, a, lines[a-1][:60], tot))
            bad += 1
    print("%s: %s" % (path, "括号平衡 OK" if bad == 0 else "发现 %d 处问题" % bad))
    sys.exit(1 if bad else 0)
