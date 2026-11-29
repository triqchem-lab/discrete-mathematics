p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
a = "--     （证书叶子 = 轨道 3, flatten 9）。直线 = (约束行 ∪ {m_i}) 的零空间, 与证书的叶子逐条相同（oracle 辛核对）。\n"
assert s.count(a) == 1, s.count(a)
s = s.replace(a, "--     直线 = (约束行 ∪ {m_i}) 的零空间, 与证书的叶子逐条相同（oracle 辛(4) 重放 .btp 轨迹核对）。\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
