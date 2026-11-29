#!/usr/bin/env python3
# 生成 M40 §2（W 的六个生成元、与 F27 正交、三条定义方程、成员判据 → 落在张成里）并追加到模块。
# 生成元的数据与证明里的系数出自同一张表 W_TERMS。用法: 20_s2.py <模块路径>
import re
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §2 W 的六个生成元' not in s, '§2 已经在文件里'

FIN3 = ('fzero', '(fsuc fzero)', '(fsuc (fsuc fzero))')
TRIT = ('T₀', 'T₁', 'T₂')


def fin6(k):
    return 'fzero' if k == 0 else '(fsuc ' + fin6(k - 1) + ')'


FIN6 = [fin6(k) for k in range(6)]

# W 的生成元: 每个是若干个基矩阵的整系数组合 [((行, 列), 系数), …]
W_TERMS = [
    [((0, 0), 1), ((2, 0), 1), ((2, 2), 2)],
    [((0, 1), 1), ((2, 0), 2)],
    [((0, 2), 1), ((2, 1), 2)],
    [((1, 0), 1), ((2, 1), 2)],
    [((1, 1), 1), ((2, 2), 2)],
    [((1, 2), 1), ((2, 0), 2), ((2, 1), 2)],
]
FREE = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]        # 自由位置 = 第 s 个生成元的「自己的」位置


def lit(sv, pos):
    """生成元 sv 在位置 pos 的值"""
    return sum(c for (p, c) in W_TERMS[sv] if p == pos) % 3


# 自检: 第 s 个生成元在自己的自由位置上是 1, 其余生成元在那里是 0
assert all(lit(sv, FREE[k]) == (1 if sv == k else 0) for sv in range(6) for k in range(6))


def ent(a, pos):
    return '(%s (%s , %s))' % (a, FIN3[pos[0]], FIN3[pos[1]])


def term_txt(pos, c):
    core = '((δc i %s) ⊗ (δc j %s))' % (FIN3[pos[0]], FIN3[pos[1]])
    return core if c == 1 else ('(T₂ ⊗ %s)' % core)


def w_body(sv):
    ts = [term_txt(p, c) for (p, c) in W_TERMS[sv]]
    out = ts[-1]
    for t in reversed(ts[:-1]):
        out = '(%s ⊕ %s)' % (t, out)
    return out


def fmt(t, base=6):
    t = re.sub(r'  +', ' ', t).strip()
    out, i, d = [], 0, 0
    while i < len(t):
        if t[i] == ' ' and re.match(r' \((trans|cong|sym) ', t[i:]):
            out.append('\n' + ' ' * (base + 2 * d))
            i += 1
            continue
        ch = t[i]
        if ch == '(':
            d += 1
        elif ch == ')':
            d -= 1
        out.append(ch)
        i += 1
    r = ''.join(out)
    assert r.count('(') == r.count(')') and d == 0, r
    return '\n' + ' ' * base + r


def T(*xs):
    out = '(' + xs[-1] + ')'
    for x in reversed(xs[:-1]):
        out = '(trans (' + x + ') ' + out + ')'
    return out


def solve(bind, lhs, rhs, args, base=8):
    """求解器调用: 绑定子名、左式、右式、原子; 整体另起一行, 缩进 base"""
    return ('\n' + ' ' * base + 'TritSolver.solve %d (λ %s →\n' % (len(bind), ' '.join(bind))
            + ' ' * (base + 19) + lhs + ' :=\n' + ' ' * (base + 19) + rhs + ')\n'
            + ' ' * (base + 2) + 'refl ' + ' '.join(args))


def rhs_sum(pos):
    """sumFin (λ s → c s ⊗ at₃ (w s) pos) 的显式形状: 右嵌套, 末尾一个 T₀"""
    inner = 'conₜ T₀'
    for sv in reversed(range(6)):
        inner = '((x%d :* conₜ %s) :+ %s)' % (sv, TRIT[lit(sv, pos)], inner)
    return inner


E1 = '(%s ⊕ (%s ⊕ %s))' % (ent('a', (0, 0)), ent('a', (1, 1)), ent('a', (2, 2)))
E2 = '(%s ⊕ (%s ⊕ (%s ⊕ %s)))' % (ent('a', (0, 2)), ent('a', (1, 0)), ent('a', (1, 2)), ent('a', (2, 1)))
E3 = '(%s ⊕ (%s ⊕ (%s ⊕ (%s ⊕ %s))))' % (ent('a', (0, 1)), ent('a', (1, 1)), ent('a', (1, 2)), ent('a', (2, 0)), ent('a', (2, 2)))


def go_clause(pos):
    """go 在位置 pos 的子句"""
    args6 = [ent('a', FREE[k]) for k in range(6)]
    rhs = rhs_sum(pos)
    pat = 'go (%s , %s)' % (FIN3[pos[0]], FIN3[pos[1]])
    if pos in FREE:
        k = FREE.index(pos)
        body = solve(['x%d' % j for j in range(6)], 'x%d' % k, rhs, args6, base=4)
    elif pos == (2, 0):
        args = args6 + [ent('a', (2, 0)), ent('a', (2, 2))]
        lhs = 'p :+ (x0 :+ (x4 :+ q)) :+ ((conₜ T₂) :* (x1 :+ (x4 :+ (x5 :+ (p :+ q)))))'
        sv = solve(['x%d' % j for j in range(6)] + ['p', 'q'], lhs, rhs, args, base=8)
        body = fmt(T('⊕-absorb @A20 E1 e1',
                    '⊕-absorb (@A20 ⊕ E1) ((T₂ ⊗ E3)) (trans (cong (λ v → (T₂ ⊗ v)) e3) (⊗-zeroʳ T₂))',
                    'SOLVEPLACEHOLDER'), base=4)
        body = body.replace('SOLVEPLACEHOLDER', sv[1:]).replace('@A20', ent('a', (2, 0)))
    elif pos == (2, 1):
        args = args6 + [ent('a', (2, 1))]
        lhs = 'p :+ ((conₜ T₂) :* (x2 :+ (x3 :+ (x5 :+ p))))'
        sv = solve(['x%d' % j for j in range(6)] + ['p'], lhs, rhs, args, base=8)
        body = fmt(T('⊕-absorb @A21 ((T₂ ⊗ E2)) (trans (cong (λ v → (T₂ ⊗ v)) e2) (⊗-zeroʳ T₂))',
                    'SOLVEPLACEHOLDER'), base=4)
        body = body.replace('SOLVEPLACEHOLDER', sv[1:]).replace('@A21', ent('a', (2, 1)))
    else:
        assert pos == (2, 2)
        args = args6 + [ent('a', (2, 2))]
        lhs = 'q :+ ((conₜ T₂) :* (x0 :+ (x4 :+ q)))'
        sv = solve(['x%d' % j for j in range(6)] + ['q'], lhs, rhs, args, base=8)
        body = fmt(T('⊕-absorb @A22 ((T₂ ⊗ E1)) (trans (cong (λ v → (T₂ ⊗ v)) e1) (⊗-zeroʳ T₂))',
                    'SOLVEPLACEHOLDER'), base=4)
        body = body.replace('SOLVEPLACEHOLDER', sv[1:]).replace('@A22', ent('a', (2, 2)))
    return '  ' + pat + ' =' + body + '\n'


W_DEF = '\n'.join('w %s = λ i j → %s' % (FIN6[sv], w_body(sv)) for sv in range(6))
ORTH = '\n'.join('orth %s %s = refl' % (FIN6[t], FIN3[k]) for t in range(6) for k in range(3))
C_CLAUSES = '\n'.join('  c %s = %s' % (FIN6[k], ent('a', FREE[k])) for k in range(6))
GO = '\n'.join(go_clause((i, j)) for i in range(3) for j in range(3))
assert GO.count('E1') + GO.count('E2') + GO.count('E3') >= 5

SEC2 = r'''--------------------------------------------------------------------------------
-- §2 W 的六个生成元、与 F27 正交、三条定义方程、成员判据
--------------------------------------------------------------------------------

-- W 的六个生成元。记号: 每个生成元 = 自己那个基矩阵 + 第 2 行上的修正项。
--   自由位置是 (0,0) (0,1) (0,2) (1,0) (1,1) (1,2)（第 0、1 行的六个）; 第 2 行由三条方程定出来:
--     a₂₂ = −(a₀₀ + a₁₁),  a₂₀ = a₀₀ − a₀₁ − a₁₂,  a₂₁ = −(a₀₂ + a₁₀ + a₁₂)
w : Fin 6 → Mat₃
WDEF
-- 都与 I、N、N² 正交（十八条全是字面量的计算）
orth : ∀ t k → (dot₃ (w t) (F27 k)) ≡ T₀
ORTH

-- W 的三条定义方程的左边（写成显式形状）。数值上它恰好刻画「与 I、N、N² 正交」; 这个等价没有进内核, 见文件头。
e₁ e₂ e₃ : (Pos 3 → Trit) → Trit
e₁ a = E1
e₂ a = E2
e₃ a = E3

W-eq : (Pos 3 → Trit) → Set
W-eq a = ((e₁ a) ≡ T₀) × (((e₂ a) ≡ T₀) × ((e₃ a) ≡ T₀))

W-eq? : ∀ a → Dec (W-eq a)
W-eq? a with (e₁ a) ≟ₜ T₀ | (e₂ a) ≟ₜ T₀ | (e₃ a) ≟ₜ T₀
... | yes p₁ | yes p₂ | yes p₃ = yes ((p₁ , (p₂ , p₃)))
... | no n₁ | _ | _ = no (λ (p₁ , _) → n₁ p₁)
... | yes _ | no n₂ | _ = no (λ (_ , (p₂ , _)) → n₂ p₂)
... | yes _ | yes _ | no n₃ = no (λ (_ , (_ , p₃)) → n₃ p₃)

-- 三条方程 ⟹ 落在 w 的张成里; 系数就是六个自由位置上的值
W-eq→span : ∀ a → W-eq a → inSpan (λ s → at₃ (w s)) a
W-eq→span a (e1 , (e2 , e3)) = (c , go)
  where
  -- 系数: 六个自由位置上的值
  c : Fin 6 → Trit
CCLAUSES
  -- 自由位置上只有自己那一片非零; 第 2 行的三个位置用一条或两条方程（补上为零的项, 再是环恒等式）
  go : ∀ x → (a x) ≡ sumFin (λ s → (c s) ⊗ (at₃ (w s) x))
GO
'''

for k, v in (('WDEF', W_DEF), ('ORTH', ORTH), ('CCLAUSES', C_CLAUSES), ('GO', GO)):
    pat = re.compile(r'^' + k + r'$', re.M)
    assert len(pat.findall(SEC2)) == 1, (k, len(pat.findall(SEC2)))
    SEC2 = pat.sub(lambda m: v, SEC2)
# 行内的三个占位符（e₁ e₂ e₃ 的定义与 go 的子句里）最后换
for k, v in (('E1', E1), ('E2', E2), ('E3', E3)):
    pat = re.compile(r'\b' + k + r'\b')
    assert len(pat.findall(SEC2)) >= 1, (k, len(pat.findall(SEC2)))
    SEC2 = pat.sub(lambda m: v, SEC2)
for chunk in SEC2.split('\n\n'):
    code = '\n'.join(l.split('--')[0] for l in chunk.split('\n'))
    assert code.count('(') == code.count(')'), ('括号不平衡', chunk[:60], code.count('('), code.count(')'))
s = s.rstrip('\n') + '\n\n' + SEC2
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
