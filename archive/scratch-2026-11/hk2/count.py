"""统计 .agda 文件里非注释行的 postulate / REWRITE 规则 / 洞 / 顶层定义数。"""
import re, sys
for p in sys.argv[1:]:
    raw = open(p, encoding='utf-8').read()
    code = [l for l in raw.split('\n') if not l.strip().startswith('--')]
    txt = '\n'.join(code)
    post = len(re.findall(r'^\s*postulate\b', txt, flags=re.M))
    rw = len(re.findall(r'\{-#\s*REWRITE', txt))
    holes = len(re.findall(r'(^|\s)\?(\s|$)', txt))
    tops = len(re.findall(r'^[^\s{-][^:\n]*?:', txt, flags=re.M))
    print("%-62s 行 %4d | postulate %d | REWRITE %d | 洞 %d | 顶层签名 %d" % (
        p.split('/')[-1], len(raw.split('\n')), post, rw, holes, tops))
