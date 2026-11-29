{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankForced3b —— M43 独立检查件（TensorRankForced3bGF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 非空转: T₂₀ 不是零张量（在 (c = δ₀, y = (0,0), z = (2,0)) 处取 2）;
--   ③ 作用在库内真实的 Laderman 23 项分解的限制上: 12 ≤ 23;
--   ④ 严格性: 假设 T₂₀ 有 11 项分解, 新定理直接导出矛盾;
--      对照: 初等机制（M38 的 ★ sub-le₃, 取 u = 2）对同一个张量只给出 5, 对「11 项分解」毫无异议。
--   ⑤ 骨架的通用性: M42 的同一个 Normalize3 / arith₃ 接受轨道 5 的读法（M41 的数据）, 给出与 M41 的 ★ normalize₅
--      逐字相同的结论, 并与 M41 的 ★★ res-bound₅ 拼出 9 ≤ r —— 通用件不依赖轨道 20。
module CheckTensorRankForced3b where

open import Data.Nat using (ℕ; zero; suc; pred; _≤_; _+_)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)
open import Relation.Nullary using (¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.NumberTheory.DiscreteFibonacci using (T₂≢T₀)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; ⊗-cancel)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (LowerBound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; rank-slice; SL-sumX)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (sumFin-sum₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; sub-le₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankForcedGenGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3bGF3
open RankLE using (ra)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-T₂₀-eval : ∀ c a b k' k → (T₂₀ c (a , b) (k' , k)) ≡ ((par B₂₀ c k' a) ⊗ (δc b k))
chk-T₂₀-eval = T₂₀-eval

chk-slice₂₀ : ∀ k c (y : Pos 3) → (T₂₀ c y (ζ₂₀ k)) ≡ ((f₂₀ c) ⊗ (g₂₀ k y))
chk-slice₂₀ = slice₂₀

chk-S₂₀-eval : ∀ u v w x (a b k : Fin 3) → (Res₂₀ u v w (δc x) (a , b) (χ₂₀ k)) ≡
  (((δc b k) ⊗ (row₂₀ (δc x) a)) ⊕ negate ((((δc a (fsuc (fsuc fzero)))) ⊗ (f₂₀ (δc x))) ⊗ (E₂₀ u v w b k)))
chk-S₂₀-eval = S₂₀-eval

chk-res-bound₂₀ : ∀ r₃ u v w → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (Res₂₀ u v w) r₃ → 9 ≤ r₃
chk-res-bound₂₀ = res-bound₂₀

chk-V₂₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r → 12 ≤ r
chk-V₂₀-bound = V₂₀-bound

--------------------------------------------------------------------------------
-- ② 非空转: T₂₀ (δ₀) (0,0) (2,0) = B₂₀ 0 (行 2, 列 0) = 2（y = (a, b) 的 a 是 A 的列, z = (k′, k) 的 k′ 是 A 的行）
--------------------------------------------------------------------------------

chk-nz : (T₂₀ (δc fzero) (fzero , fzero) (fsuc (fsuc fzero) , fzero)) ≡ T₂
chk-nz = refl

--------------------------------------------------------------------------------
-- ③ Laderman 分解限制到 V₂₀ 上: 12 ≤ 23
--------------------------------------------------------------------------------

-- 先搬成切片张量 FT 上的分解（M37 的 rank-lower-11 里同一步）
ρFT : RankLE Mat₃ (Pos 3) (Out 3) FT 23
ρFT = rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) (λ ν x → at₃ ν x) (rankLE₃→idx 3 23 rank-laderman))

-- 沿 c ↦ par B₂₀ c 拉回: FT (par B₂₀ c) y z = T₂₀ c y z
ρV : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ 23
ρV = rank-pull (Fin 3 → Trit) FT (par B₂₀) ρFT

chk-laderman : 12 ≤ 23
chk-laderman = V₂₀-bound 23 ρV

--------------------------------------------------------------------------------
-- ④ 严格性, 以及与初等机制的对照
--------------------------------------------------------------------------------

chk-no-11 : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ 11 → ⊥
chk-no-11 ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₂₀-bound 11 ρ)

-- B₂₀ 的三个基矩阵线性无关: 位置 (2,0) 上只有第一个非零（取 2）, (2,1) 上只有第二个, (2,2) 上只有第三个
inj₂₀ : ∀ (c : Fin 3 → Trit) → (∀ i j → (par B₂₀ c) i j ≡ T₀) → ∀ k → (c k) ≡ T₀

-- 位置 (2, 0): 第一个基矩阵取 2, 其余取 0, 所以 (c₀ ⊗ T₂) ≡ T₀; 乘 2 可消去
-- （求解器只证整系数恒等式, 2·c₀ = c₀ 它证不了 —— 消去走 ⊗-cancel）
inj₂₀ c z fzero = ⊗-cancel T₂ T₂≢T₀ (c fzero) T₀ h₀
  where
  eq₀ : (((c fzero) ⊗ T₂) ⊕ (((c (fsuc fzero)) ⊗ T₀) ⊕ ((c (fsuc (fsuc fzero))) ⊗ T₀))) ≡ (T₂ ⊗ (c fzero))
  eq₀ = TritSolver.solve 3 (λ c₀ c₁ c₂ → ((c₀ :* (conₜ T₂)) :+ ((c₁ :* (conₜ T₀)) :+ (c₂ :* (conₜ T₀)))) := ((conₜ T₂) :* c₀)) refl (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))
  h₀ : (T₂ ⊗ (c fzero)) ≡ T₀
  h₀ = trans (sym eq₀) (trans (sym (sumFin-sum₃ (λ j → (c j) ⊗ (B₂₀ j (fsuc (fsuc fzero)) fzero)))) (z (fsuc (fsuc fzero)) fzero))

-- 位置 (2, 1): 只有第二个基矩阵取 1
inj₂₀ c z (fsuc fzero) =
  trans (sym eq₁) (trans (sym (sumFin-sum₃ (λ j → (c j) ⊗ (B₂₀ j (fsuc (fsuc fzero)) (fsuc fzero))))) (z (fsuc (fsuc fzero)) (fsuc fzero)))
  where
  eq₁ : (((c fzero) ⊗ T₀) ⊕ (((c (fsuc fzero)) ⊗ T₁) ⊕ ((c (fsuc (fsuc fzero))) ⊗ T₀))) ≡ (c (fsuc fzero))
  eq₁ = TritSolver.solve 3 (λ c₀ c₁ c₂ → ((c₀ :* (conₜ T₀)) :+ ((c₁ :* (conₜ T₁)) :+ (c₂ :* (conₜ T₀)))) := c₁) refl (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))

-- 位置 (2, 2): 只有第三个基矩阵取 1
inj₂₀ c z (fsuc (fsuc fzero)) =
  trans (sym eq₂) (trans (sym (sumFin-sum₃ (λ j → (c j) ⊗ (B₂₀ j (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))))) (z (fsuc (fsuc fzero)) (fsuc (fsuc fzero))))
  where
  eq₂ : (((c fzero) ⊗ T₀) ⊕ (((c (fsuc fzero)) ⊗ T₀) ⊕ ((c (fsuc (fsuc fzero))) ⊗ T₁))) ≡ (c (fsuc (fsuc fzero)))
  eq₂ = TritSolver.solve 3 (λ c₀ c₁ c₂ → ((c₀ :* (conₜ T₀)) :+ ((c₁ :* (conₜ T₀)) :+ (c₂ :* (conₜ T₁)))) := c₂) refl (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))

-- 对照: 初等机制（M38 的 ★ sub-le₃, u = 2）只给出 5
chk-elem : LowerBound T₂₀ 5
chk-elem = sub-le₃ 2 B₂₀ inj₂₀

-- 它对「11 项分解」毫无异议（给出 5 ≤ 11）; 新定理说 11 项分解不存在（chk-no-11）
chk-elem-accepts-11 : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ 11 → 5 ≤ 11
chk-elem-accepts-11 ρ = chk-elem 11 ρ

--------------------------------------------------------------------------------
-- ⑤ 骨架的通用性: 同一个 Normalize3 接受轨道 5 的读法
--------------------------------------------------------------------------------

-- 轨道 5 的见证值是 2: g₅ b (z₅ b′) = 2·[b = b′]
g₅-w : ∀ b b' → (g₅ b (z₅ b')) ≡ ((δc b b') ⊗ T₂)
-- g₅ b (2, b′) = ((δc 2 2) ⊗ (δc b b′)) ⊗ T₂ = (T₁ ⊗ δc b b′) ⊗ T₂。不能写 refl: Trit 的 _⊗_ 先在第二变元上分裂,
-- T₁ ⊗ x = x 对卡住的 x 不归约（这次实测; M43 里凡遇到这种因子我都显式写了, 所以没有暴露）
g₅-w b b' = TritSolver.solve 1 (λ d → (((conₜ T₁) :* d) :* (conₜ T₂)) := (d :* (conₜ T₂))) refl (δc b b')

-- M41 的 slice₅ 把 y 拆成两个参数; Normalize3 要把 y 当一个参数
slice₅-y : ∀ b c (y : Out 3) → (T₅′ c y (y₅ b)) ≡ ((f₅ c) ⊗ (g₅ b y))
slice₅-y b c (k' , k) = slice₅ b c k' k

module N₅ = Normalize3 (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ y₅ f₅ g₅ slice₅-y z₅ T₂ g₅-w T₂≢T₀ (δc fzero) refl

-- 结论与 M41 的 ★ normalize₅ 逐字相同（余项就是 M41 的 Res₅）
chk-generic-normalize₅ : ∀ r → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ r →
  Σ ((Pos 3 → Trit) × ((Pos 3 → Trit) × (Pos 3 → Trit)))
    (λ uvw → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (Res₅ (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw))) (pred (pred (pred r))))
chk-generic-normalize₅ = N₅.normalize

-- 用通用件的规范化 + M41 自己的余项下界, 拼出轨道 5 的 9（显式投影, 不用 with）
chk-generic-orbit5 : ∀ r → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ r → 9 ≤ r
chk-generic-orbit5 r ρ =
  arith₃ 5 r (res-bound₅ (pred (pred (pred r))) (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw)) (proj₂ n))
  where
  n = N₅.normalize r ρ
  uvw = proj₁ n
