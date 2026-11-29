#!/usr/bin/env python3
# 生成 Matrix3PiecesOfGF3.agda 里 pieces-cons 的四段 part 证明与两条 asm（每层显式代入, 自检括号平衡）。
# 用法: python3 gen_piecesof_region.py <模块路径>
import re
import sys

p = sys.argv[1]
s = open(p, encoding='utf-8').read()
a = s.index('  -- 第 0 项: 低段上 oneIf')
b = s.index('--------------------------------------------------------------------------------\n-- §3')


def W(wrap, inner):
    assert wrap.count('§') == 1, wrap
    return wrap.replace('§', inner)


def ok(t):
    assert t.count('(') == t.count(')'), t
    return t


def chain(es):
    out = es[-1]
    for e in reversed(es[:-1]):
        out = "(trans " + e + " " + out + ")"
    return ok(out)


def fmt(t, base=4):
    """先压掉多余空格, 再在每个（前面带空格的）(trans / (cong / (sym 之前断行; 缩进 = base + 2 × 括号深度"""
    t = re.sub(r'  +', ' ', t).strip()
    out, i = [], 0
    while i < len(t):
        m = re.match(r' \((trans|cong₂|cong|sym) ', t[i:]) if t[i] == ' ' else None
        if m:
            joined = ''.join(out)
            d = joined.count('(') - joined.count(')')
            out.append('\n' + ' ' * (base + 2 * d) + '(' + m.group(1) + ' ')
            i += len(m.group(0))
        else:
            out.append(t[i])
            i += 1
    r = ''.join(out)
    assert r.count('(') == r.count(')'), r
    return r


# ---------------- part₁ ----------------
T = "(⊗-identityˡ (((ℓ s v) i) ⊗ ((rv s v) j)))"
T = W("(trans (cong (λ y → (T₁ ⊗ (((ℓ s v) i) ⊗ y))) (cong (λ g → (g j)) (rv-↑ˡ v))) §)", T)
T = W("(trans (cong (λ y → (T₁ ⊗ (y ⊗ (rv' (v ↑ˡ N) j)))) (cong (λ g → (g i)) (ℓ-↑ˡ v))) §)", T)
T = W("(trans (cong (λ x → (x ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j)))) (oneIf-yes {suc r} fzero fzero refl)) §)", T)
T = W("(trans (cong (λ o → (oneIf o fzero) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j))) (own-↑ˡ v)) §)", T)
p1 = ok(T)
# ---------------- part₂ ----------------
T = "(⊗-zeroˡ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j)))"
T = W("(trans (cong (λ x → (x ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j)))) (oneIf-no (fsuc (own pc w)) fzero (λ ()))) §)", T)
T = W("(trans (cong (λ o → (oneIf o fzero) ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j))) (own-↑ʳ w)) §)", T)
p2 = ok(T)
# ---------------- part₃ ----------------
T = "(⊗-zeroˡ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j)))"
T = W("(trans (cong (λ x → (x ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j)))) (oneIf-no fzero (fsuc t′) (λ ()))) §)", T)
T = W("(trans (cong (λ o → (oneIf o (fsuc t′)) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j))) (own-↑ˡ v)) §)", T)
p3 = ok(T)
# ---------------- part₄ ----------------
T = "(cong (λ y → ((oneIf (own pc w) t′) ⊗ (((ℓP pc w) i) ⊗ y))) (cong (λ g → (g j)) (rv-↑ʳ w)))"
T = W("(trans (cong (λ y → ((oneIf (own pc w) t′) ⊗ (y ⊗ (rv' (k ↑ʳ w) j)))) (cong (λ g → (g i)) (ℓ-↑ʳ w))) §)", T)
T = W("(trans (cong (λ x → (x ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j)))) (oneIf-fsuc (own pc w) t′)) §)", T)
T = W("(trans (cong (λ o → (oneIf o (fsuc t′)) ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j))) (own-↑ʳ w)) §)", T)
p4 = ok(T)
# ---------------- asm ----------------
S1 = "sumFin (λ v → (oneIf (own' (v ↑ˡ N)) fzero) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j)))"
fz = chain([
    "(sumFin-↑ k N (λ u → (oneIf (own' u) fzero) ⊗ ((ℓ' u i) ⊗ (rv' u j))))",
    "(cong (λ y → (" + S1 + ") ⊕ y) (part₂ i j))",
    "(⊕-identityʳ (" + S1 + "))",
    "(part₁ i j)",
    "(sym (isSum s i j))",
])
fs = chain([
    "(sumFin-↑ k N (λ u → (oneIf (own' u) (fsuc t′)) ⊗ ((ℓ' u i) ⊗ (rv' u j))))",
    "(cong₂ (λ p q → (p ⊕ q)) (part₃ t′ i j) (part₄ t′ i j))",
    "(cong (λ y → (T₀ ⊕ y)) (sym (assemble pc t′ i j)))",
    "(⊕-identityˡ (a t′ (i , j)))",
])

new = (
    "  -- 第 0 项: 低段上 oneIf (own' u) fzero = 1, 片就是 s 的片\n"
    "  part₁ : ∀ i j → sumFin (λ v → (oneIf (own' (v ↑ˡ N)) fzero) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j))) ≡\n"
    "                   sumFin (λ v → ((ℓ s v) i) ⊗ ((rv s v) j))\n"
    "  part₁ i j = sumFin-cong λ v →\n    " + fmt(p1) + "\n\n"
    "  -- 高段上的项全是零: oneIf (fsuc _) fzero = 0\n"
    "  part₂ : ∀ i j → sumFin (λ w → (oneIf (own' (k ↑ʳ w)) fzero) ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j))) ≡ T₀\n"
    "  part₂ i j = sumFin-zero' _ λ w →\n    " + fmt(p2) + "\n\n"
    "  -- 低段上的项全是零: oneIf fzero (fsuc t′) = 0\n"
    "  part₃ : ∀ t′ i j → sumFin (λ v → (oneIf (own' (v ↑ˡ N)) (fsuc t′)) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j))) ≡ T₀\n"
    "  part₃ t′ i j = sumFin-zero' _ λ v →\n    " + fmt(p3) + "\n\n"
    "  -- 高段上就是原有的片\n"
    "  part₄ : ∀ t′ i j → sumFin (λ w → (oneIf (own' (k ↑ʳ w)) (fsuc t′)) ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j))) ≡\n"
    "                   sumFin (λ w → (oneIf (own pc w) t′) ⊗ ((ℓP pc w i) ⊗ (rvP pc w j)))\n"
    "  part₄ t′ i j = sumFin-cong λ w →\n    " + fmt(p4) + "\n\n"
    "  -- 拼装等式: 用 sumFin-↑ 把和拆成低段 ⊕ 高段, 低段、高段各由上面的四段给出\n"
    "  asm : ∀ t i j → (consA a₀ a t) (i , j) ≡ sumFin (λ u → (oneIf (own' u) t) ⊗ ((ℓ' u i) ⊗ (rv' u j)))\n"
    "  -- 第 0 项: sumFin G ≡ S₁ ⊕ T₀ ≡ S₁ ≡ Σ (s 的片) ≡ a₀ (i, j), 再取 sym\n"
    "  asm fzero i j = sym\n    " + fmt(fz) + "\n"
    "  -- 其余的项: sumFin G′ ≡ T₀ ⊕ (原有的片之和) ≡ T₀ ⊕ a t′ (i, j) ≡ a t′ (i, j), 再取 sym\n"
    "  asm (fsuc t′) i j = sym\n    " + fmt(fs) + "\n\n")
s = s[:a] + new + s[b:]
open(p, 'w', encoding='utf-8').write(s)
print('→ %d bytes, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
