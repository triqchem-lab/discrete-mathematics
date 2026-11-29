p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
a = "  where\n  open Walk N (suc L′) d ω Y Z T L′ ρ cl μ inv0\n\n  -- 每一项的类与倍数"
assert s.count(a) == 1
s = s.replace(a, "  where\n  -- 每一项的类与倍数")
a = "  inv0 : ∀ i k → (ra ρ i k) ≡ ((μ i) ⊗ (ω (cl i) k))\n  inv0 i k = proj₂ (proj₂ (cls i)) k\n"
assert s.count(a) == 1
s = s.replace(a, a + "\n  -- 走树用的引理（open 要放在 cl / μ / inv0 之后: where 里的兄弟定义按次序）\n  open Walk N (suc L′) d ω Y Z T L′ ρ cl μ inv0\n")
open(p, 'w', encoding='utf-8').write(s)
