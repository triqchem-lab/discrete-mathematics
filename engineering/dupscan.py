"""手工模拟重名门禁（本机门禁是薄壳）: 新增模块的每个顶层签名(名字 + 类型, 空白归一),
在库内其它模块里是否有一字相同的签名; 另列出「同名不同型」供参考。"""
import re, sys, os
NEW = sys.argv[1:]
sig_re = re.compile(r'^([^\s:{\-][^:\n]*?)\s*:(.*)$')
def sigs(path):
    out = []
    for l in open(path, encoding='utf-8'):
        if l.lstrip().startswith('--') or l.startswith(' ') or l.startswith('{-#'):
            continue
        m = sig_re.match(l.rstrip('\n'))
        if m:
            name = m.group(1).strip()
            typ = re.sub(r'\s+', ' ', m.group(2).strip())
            out.append((name, 'sig:' + typ))
        else:
            m = re.match(r'^(record|data) (\S+)', l)
            if m:
                out.append((m.group(2), 'type:' + m.group(1)))
            else:
                m = re.match(r'^pattern (\S+)', l)
                if m:
                    out.append((m.group(1), 'pattern'))
    return out
# 全库索引（只取每个签名的首行; 多行签名只比首行）
index = {}
nfiles = 0
for root, _, files in os.walk('src/Sovereign'):
    for f in files:
        if f.endswith('.agda'):
            p = os.path.join(root, f)
            nfiles += 1
            for name, typ in sigs(p):
                index.setdefault((name, typ), []).append(p)
print('库内 .agda 文件数:', nfiles)
bad = 0
for p in NEW:
    s = sigs(p)
    print('%s: %d 个顶层签名' % (os.path.basename(p), len(s)))
    for name, typ in s:
        others = [q for q in index.get((name, typ), []) if os.path.abspath(q) != os.path.abspath(p)]
        if others:
            bad += 1
            print('  ✗ 完全相同的签名已在别处:', name, '|', typ[:70], '|', others[:2])
    same = {}
    for name, typ in s:
        for (n2, t2), qs in index.items():
            if n2 == name and t2 != typ:
                for q in qs:
                    if os.path.abspath(q) != os.path.abspath(p):
                        same.setdefault(name, set()).add(q)
    for name, qs in sorted(same.items()):
        print('  · 同名不同型:', name, '←', len(qs), '个其它模块', sorted(qs)[:3])
print('完全相同的签名数:', bad)
sys.exit(1 if bad else 0)
