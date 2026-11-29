p = '/tmp/hk2/probe-rank3/m43/gen_m43.py'
s = open(p, encoding='utf-8').read()
pairs = [
    ("open import Sovereign.Algebra.NumberTheory.DiscreteFibonacci using (T₂≢T₀)\n",
     "open import Sovereign.Algebra.NumberTheory.DiscreteFibonacci using (T₂≢T₀; T₀≢T₁)\n"),
    ("""T₁≢T₀ : T₁ ≢ T₀
T₁≢T₀ ()

-- M42 的通用模块在轨道 20 上的实例: 切片读法 slice₂₀, 见证值 t = 1
module N₃ = Normalize3 (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ ζ₂₀ f₂₀ g₂₀ slice₂₀ ω₂₀ T₁ g₂₀-w T₁≢T₀ (δc fzero) refl
""",
     """-- M42 的通用模块在轨道 20 上的实例: 切片读法 slice₂₀, 见证值 t = 1（t ≠ 0 取自 DiscreteFibonacci 的 T₀≢T₁）
module N₃ = Normalize3 (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ ζ₂₀ f₂₀ g₂₀ slice₂₀ ω₂₀ T₁ g₂₀-w (λ h → T₀≢T₁ (sym h)) (δc fzero) refl
"""),
    ("--   · §2 T₁≢T₀、module N₃（Normalize3 的实例）、Res₂₀、★ normalize₂₀;",
     "--   · §2 module N₃（Normalize3 的实例）、Res₂₀、★ normalize₂₀;"),
]
for a, b in pairs:
    assert s.count(a) == 1, (a[:60], s.count(a))
    s = s.replace(a, b)
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok', len(s.encode()))
