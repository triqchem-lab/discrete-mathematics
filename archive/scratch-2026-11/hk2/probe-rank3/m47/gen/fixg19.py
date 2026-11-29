p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
a = "--     i = 0: M₀ 的秩是 1, 张量恰为 3 项（证书叶子 = 轨道 1, flatten 3）; i = 1, 2, 3: M_i 可逆, 张量至少 9 项\n"
assert s.count(a) == 1, s.count(a)
b = ("--     i = 0: M₀ = E₂₂ 的秩是 1, 张量至少 3 项（hyp₇; 证书叶子 = 轨道 1, flatten 3; 「恰为 3 项」[直觉·未验证: M39 里 E₀₀ 的 3 项切片分解可以搬过来, 本件没有做]）;\n"
     "--     i = 1, 2, 3: M_i 可逆, 张量至少 9 项（hyp₁ hyp₂ hyp₃; 证书叶子 = 轨道 3, flatten 9）。\n")
s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
