#!/usr/bin/env python3
# 生成 M41 §3a（余项在切片 y = (2, b) 上的显式形状; 一条 14 原子的环恒等式, 不分情况）。
# 环语法项全部由函数构造并断言平衡。用法: 30_s3a.py <模块路径>
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §3 余项的下界' not in s, '§3 已经在文件里'


def R(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = '(' + out + ' :* ' + x + ')'
    return out


def P(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = '(' + out + ' :+ ' + x + ')'
    return out


def N(x):
    return '(:- ' + x + ')'


fc, gx = 'fx', 'gx'
p, q, l0, l1, l2, r = 'p', 'q', 'l0', 'l1', 'l2', 'r'
a8, a9, a10, a11, a12, a13 = 'a8', 'a9', 'a10', 'a11', 'a12', 'a13'
T1, T2 = '(conₜ T₁)', '(conₜ T₂)'

# 余项里的三个第二因子（切片 y = (2,b), 位置 z = (k′,k)）
G0 = R(R(q, l0), T2)
G1 = P(R(R(q, l1), T2), N(R(a8, G0)))
G2 = P(P(R(R(q, l2), T2), N(R(a10, G0))), N(R(a11, G1)))
LHS = P(P(P(R(P(R(fc, p), R(gx, q)), r), N(R(fc, R(G0, a9)))), N(R(fc, R(G1, a12)))), N(R(fc, R(G2, a13))))

# E(b, k): 强制项在 z = (2, k) 处的合计
E0 = R(R(T1, l0), T2)
E1 = P(R(R(T1, l1), T2), N(R(a8, E0)))
E2 = P(P(R(R(T1, l2), T2), N(R(a10, E0))), N(R(a11, E1)))
E = P(P(R(E0, a9), R(E1, a12)), R(E2, a13))
RHS = P(R(r, P(R(fc, p), R(gx, q))), N(R(R(q, fc), E)))

SOLVE = ('(TritSolver.solve 14 (λ fx gx p q l0 l1 l2 r a8 a9 a10 a11 a12 a13 → ' + LHS + ' := ' + RHS + ') refl '
         + ' '.join(['(f₅ c)', '(f₅¹ c)', '(δc k\' (fsuc fzero))', '(δc k\' (fsuc (fsuc fzero)))', '(δc fzero k)',
                     '(δc (fsuc fzero) k)', '(δc (fsuc (fsuc fzero)) k)', '(δc b k)', '(u (y₅ (fsuc fzero)))', '(u (r₅ b))',
                     '(u (y₅ (fsuc (fsuc fzero))))', '(v (y₅ (fsuc (fsuc fzero))))', '(v (r₅ b))', '(w (r₅ b))']) + ')')
for t in (LHS, RHS, SOLVE):
    assert t.count('(') == t.count(')'), t[:60]

fA, G0A, G1A, G2A = '(f₅ c)', "(g₅ fzero (k' , k))", "(g₅¹ u (k' , k))", "(g₅² u v (k' , k))"
uA, vA, wA = '(u (r₅ b))', '(v (r₅ b))', '(w (r₅ b))'
def TA(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = '(' + out + ' ⊗ ' + x + ')'
    return out


def TP(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = '(' + out + ' ⊕ ' + x + ')'
    return out


def NG(x):
    return '(negate ' + x + ')'


LAM = ('(λ t → ' + TP(TP(TP('t', NG(TA(fA, TA(G0A, uA)))), NG(TA(fA, TA(G1A, vA)))), NG(TA(fA, TA(G2A, wA)))) + ')')
assert LAM.count('(') == LAM.count(')')

SEC3 = r'''--------------------------------------------------------------------------------
-- §3 余项的下界
--------------------------------------------------------------------------------

-- 三个秩 2 切片的位置 y = (2, b)
r₅ : Fin 3 → Pos 3
r₅ b = (fsuc (fsuc fzero) , b)

-- 强制项在切片 y = (2, b) 上、z = (2, k) 处的合计: 三个未知量只通过它进入余项
E₅ : (Pos 3 → Trit) → (Pos 3 → Trit) → (Pos 3 → Trit) → Fin 3 → Fin 3 → Trit
E₅ u v w b k =
  (((g₅ fzero (z₅ k)) ⊗ (u (r₅ b))) ⊕ ((g₅¹ u (z₅ k)) ⊗ (v (r₅ b))))
  ⊕ ((g₅² u v (z₅ k)) ⊗ (w (r₅ b)))

-- ★ 余项在切片 y = (2, b) 上的显式形状: T₅ 的那一部分带因子 [b = k], 强制项带因子 [k′ = 2]
--   （14 个原子的环恒等式, 不分情况）
S₅-eval : ∀ u v w b c (k' k : Fin 3) → (Res₅ u v w c (k' , k) (r₅ b)) ≡
  (((δc b k) ⊗ (((f₅ c) ⊗ (δc k' (fsuc fzero))) ⊕ ((f₅¹ c) ⊗ (δc k' (fsuc (fsuc fzero))))))
   ⊕ negate (((δc k' (fsuc (fsuc fzero))) ⊗ (f₅ c)) ⊗ (E₅ u v w b k)))
S₅-eval u v w b c k' k = trans (cong @LAM@ (slice₅′ b c k' k)) @SOLVE@
'''

assert SEC3.count('@SOLVE@') == 1
SEC3 = SEC3.replace('@LAM@', LAM).replace('@SOLVE@', SOLVE)
for chunk in SEC3.split('\n\n'):
    code = '\n'.join(l.split('--')[0] for l in chunk.split('\n'))
    assert code.count('(') == code.count(')'), ('括号不平衡', chunk[:70], code.count('('), code.count(')'))
s = s.rstrip('\n') + '\n\n' + SEC3
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
