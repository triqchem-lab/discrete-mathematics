{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankForced3 —— M41 独立检查件（TensorRankForced3GF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 非空转: T₅ 不是零张量（在 (c = δ₀, y = (2,0), z = (1,0)) 处取 1）;
--   ③ 作用在库内真实的 Laderman 23 项分解的限制上: 9 ≤ 23;
--   ④ 严格性: 假设 T₅ 有 8 项分解, 新定理直接导出矛盾;
--      对照: 初等机制（M38 的 ★ sub-le₃, 取 n = 2）对同一个张量只给出 4, 对「8 项分解」毫无异议。
module CheckTensorRankForced3 where

open import Data.Nat using (ℕ; zero; suc; pred; _≤_; _+_)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)
open import Relation.Nullary using (¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-identityʳ)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (LowerBound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; rank-slice; SL-sumX)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (sumFin-sum₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; sub-le₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3
open RankLE using (ra)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-T₅-eval : ∀ c a b k' k → (T₅ c (a , b) (k' , k)) ≡ ((par B₅ c k' a) ⊗ (δc b k))
chk-T₅-eval = T₅-eval

chk-normalize₅ : ∀ r → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ r →
  Σ ((Pos 3 → Trit) × ((Pos 3 → Trit) × (Pos 3 → Trit)))
    (λ uvw → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (Res₅ (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw))) (pred (pred (pred r))))
chk-normalize₅ = normalize₅

chk-res-bound₅ : ∀ r₃ u v w → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (Res₅ u v w) r₃ → 6 ≤ r₃
chk-res-bound₅ = res-bound₅

chk-V₅-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ r → 9 ≤ r
chk-V₅-bound = V₅-bound

--------------------------------------------------------------------------------
-- ② 非空转: T₅ (δ₀) (2,0) (1,0) = B₅ 0 (1,2) = 1
--------------------------------------------------------------------------------

chk-nz : (T₅ (δc fzero) (fsuc (fsuc fzero) , fzero) (fsuc fzero , fzero)) ≡ T₁
chk-nz = refl

--------------------------------------------------------------------------------
-- ③ Laderman 分解限制到 V₅ 上: 9 ≤ 23
--------------------------------------------------------------------------------

-- 先搬成切片张量 FT 上的分解（M37 的 rank-lower-11 里同一步）
ρFT : RankLE Mat₃ (Pos 3) (Out 3) FT 23
ρFT = rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) (λ ν x → at₃ ν x) (rankLE₃→idx 3 23 rank-laderman))

-- 沿 c ↦ par B₅ c 拉回: FT (par B₅ c) y z = T₅ c y z
ρV : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ 23
ρV = rank-pull (Fin 2 → Trit) FT (par B₅) ρFT

chk-laderman : 9 ≤ 23
chk-laderman = V₅-bound 23 ρV

--------------------------------------------------------------------------------
-- ④ 严格性, 以及与初等机制的对照
--------------------------------------------------------------------------------

chk-no-8 : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ 8 → ⊥
chk-no-8 ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₅-bound 8 ρ)

-- B₅ 的两个基矩阵线性无关: 位置 (1,2) 上只有第一个非零, 位置 (2,2) 上只有第二个非零
inj : ∀ (c : Fin 2 → Trit) → (∀ i j → (par B₅ c) i j ≡ T₀) → ∀ k → (c k) ≡ T₀
inj c z fzero =
  (trans (sym eq₀)
              (trans (sym (sumFin-sum₂ (λ j → (c j) ⊗ (B₅ j (fsuc fzero) (fsuc (fsuc fzero))))))
                    (z (fsuc fzero) (fsuc (fsuc fzero)))))
  where
  -- 位置 (1,2) 上: 第一个基矩阵取 1, 第二个取 0
  eq₀ : ((c fzero) ⊗ T₁) ⊕ ((c (fsuc fzero)) ⊗ T₀) ≡ (c fzero)
  eq₀ = TritSolver.solve 2 (λ c₀ c₁ → (c₀ :* conₜ T₁) :+ (c₁ :* conₜ T₀) := c₀) refl (c fzero) (c (fsuc fzero))

inj c z (fsuc fzero) =
  (trans (sym eq₁)
              (trans (sym (sumFin-sum₂ (λ j → (c j) ⊗ (B₅ j (fsuc (fsuc fzero)) (fsuc (fsuc fzero))))))
                    (z (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))))
  where
  -- 位置 (2,2) 上: 第一个基矩阵取 0, 第二个取 1
  eq₁ : ((c fzero) ⊗ T₀) ⊕ ((c (fsuc fzero)) ⊗ T₁) ≡ (c (fsuc fzero))
  eq₁ = TritSolver.solve 2 (λ c₀ c₁ → (c₀ :* conₜ T₀) :+ (c₁ :* conₜ T₁) := c₁) refl (c fzero) (c (fsuc fzero))

-- 对照: 初等机制（M38 的 ★ sub-le₃, n = 2）只给出 4
chk-elem : LowerBound T₅ 4
chk-elem = sub-le₃ 1 B₅ inj

-- 它对「8 项分解」毫无异议（给出 4 ≤ 8）; 新定理说 8 项分解不存在（chk-no-8）
chk-elem-accepts-8 : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ 8 → 4 ≤ 8
chk-elem-accepts-8 ρ = chk-elem 8 ρ
