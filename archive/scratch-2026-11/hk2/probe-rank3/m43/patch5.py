p = '/tmp/hk2/probe-rank3/m43/gen_m43.py'
s = open(p, encoding='utf-8').read()
a = r'''-- ★★ 轨道 20 的张量至少 12 项: 三次规范化 ⟹ 余项 r ∸ 3 项, 余项至少 9 项
V₂₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r → 12 ≤ r
V₂₀-bound r ρ with normalize₂₀ r ρ
... | (u , (v , w)) , ρ₃ = arith₃ 8 r (res-bound₂₀ (pred (pred (pred r))) u v w ρ₃)
'''
b = r'''-- ★★ 轨道 20 的张量至少 12 项: 三次规范化 ⟹ 余项 r ∸ 3 项, 余项至少 9 项
--   写成显式投影而不是 with: 对 normalize₂₀ r ρ 做 with 抽象, 类型检查 25 分钟跑不完; 这一种写法 3 秒。
--   （同立项 C 线记过的「with 抽象跑不完」; M41 的 with normalize₅ r ρ 没有这个问题, 原因我没有查明 [未验证]）
V₂₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r → 12 ≤ r
V₂₀-bound r ρ =
  arith₃ 8 r (res-bound₂₀ (pred (pred (pred r))) (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw)) (proj₂ n))
  where
  n = normalize₂₀ r ρ
  uvw = proj₁ n
'''
assert s.count(a) == 1
s = s.replace(a, b)
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok', len(s.encode()))
