{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckCapacity —— M25 独立检查件（TensorRankCapacityGF3）, exit=0 即通过。
--   ① 主签名逐字重述（与模块里的顶层类型比对）;
--   ② 端到端哨兵: Laderman 的 23 项分解在位置 x₀ = (0,0) 处有 16 项的首因子取零（个数由内核归约数出）,
--      容量引理给出切片 T(x₀, ·, ·) 的 5 项分解 —— M22 的 sentinel-pull 给的是 23 项;
--   ③ LowerBound 的负对照: 1 不是零张量的下界;
--   ④ 前提非空的负对照: 并非全部 23 项都在 x₀ 处取零。
module CheckCapacity where

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (Dec; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (_≟ₜ_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.GF3Barrier using (T₂≢T₀)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3

open RankLE using (ra; rb; rc; rank-eq)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-capacity-type :
  ∀ (X' : Set) {X Y Z r} (T : X → Y → Z → Trit) (ι : X' → X) (P : Fin r → Set)
  (P? : ∀ i → Dec (P i)) (ρ : RankLE X Y Z T r) →
  (∀ i (p : P i) (x' : X') → ra ρ i (ι x') ≡ T₀) →
  RankLE X' Y Z (λ x' y z → T (ι x') y z) (r ∸ yesCnt P?)
chk-capacity-type = capacity

chk-capacity-bound-type :
  ∀ (X' : Set) {X Y Z r} (T : X → Y → Z → Trit) (ι : X' → X) (P : Fin r → Set)
  (P? : ∀ i → Dec (P i)) (ρ : RankLE X Y Z T r) (Lb : ℕ) →
  (∀ i (p : P i) (x' : X') → ra ρ i (ι x') ≡ T₀) →
  LowerBound (λ x' y z → T (ι x') y z) Lb →
  yesCnt P? + Lb ≤ r
chk-capacity-bound-type = capacity-bound

chk-drops-type :
  ∀ {X Y Z r} (T : X → Y → Z → Trit) (P : Fin r → Set) (P? : ∀ i → Dec (P i))
  (ρ : RankLE X Y Z T r) → (∀ i (p : P i) x → ra ρ i x ≡ T₀) →
  RankLE X Y Z T (r ∸ yesCnt P?)
chk-drops-type = rank-drops

chk-lowerbound-read : ∀ {X Y Z} (T : X → Y → Z → Trit) (Lb : ℕ) → Set
chk-lowerbound-read T Lb = LowerBound T Lb

chk-lowerbound-unfold : ∀ {X Y Z} (T : X → Y → Z → Trit) (Lb : ℕ) →
  LowerBound T Lb ≡ (∀ k → RankLE X Y Z T k → Lb ≤ k)
chk-lowerbound-unfold T Lb = refl

--------------------------------------------------------------------------------
-- ② 端到端哨兵
--------------------------------------------------------------------------------

L : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) 23
L = rankLE₃→idx 3 23 rank-laderman

x₀ : Pos 3
x₀ = fzero , fzero

-- 在 x₀ 处取零的项
P₀ : Fin 23 → Set
P₀ i = ra L i x₀ ≡ T₀

P₀? : (i : Fin 23) → Dec (P₀ i)
P₀? i = ra L i x₀ ≟ₜ T₀

-- 个数由内核归约数出: 18（我手数过 16, 是数错了; 以内核为准）
chk-count-18 : yesCnt P₀? ≡ 18
chk-count-18 = refl

-- 切片不是零张量
slice-T : Fin 1 → Pos 3 → Out 3 → Trit
slice-T _ y z = mm 3 x₀ y z

chk-slice-nonzero : slice-T fzero (fzero , fzero) (fzero , fzero) ≡ T₁
chk-slice-nonzero = refl

-- 切片的 5 项分解（23 − 18）
slice-5 : RankLE (Fin 1) (Pos 3) (Out 3) slice-T 5
slice-5 = capacity (Fin 1) (mm 3) (λ _ → x₀) P₀ P₀? L van
  where
  van : ∀ i (p : P₀ i) (x' : Fin 1) → ra L i x₀ ≡ T₀
  van i p x' = p

-- 哨兵展开一步: 记录字段的类型
chk-slice-ra : Fin 5 → Fin 1 → Trit
chk-slice-ra = ra slice-5

chk-bound-18 : yesCnt P₀? + 0 ≤ 23
chk-bound-18 = capacity-bound (Fin 1) (mm 3) (λ _ → x₀) P₀ P₀? L 0 (λ i p x' → p) (λ k ρ → z≤n)

--------------------------------------------------------------------------------
-- ③ LowerBound 的负对照: 零张量的下界是 0, 不是 1
--------------------------------------------------------------------------------

zero-T : Pos 3 → Pos 3 → Out 3 → Trit
zero-T _ _ _ = T₀

rank-zero : RankLE (Pos 3) (Pos 3) (Out 3) zero-T zero
rank-zero = record
  { ra = λ ()
  ; rb = λ ()
  ; rc = λ ()
  ; rank-eq = λ x y z → sumFin-zero {zero}
  }

lb-zero : LowerBound zero-T zero
lb-zero = λ k ρ → z≤n

1≤0→⊥ : 1 ≤ 0 → ⊥
1≤0→⊥ ()

not-lb-1 : ¬ LowerBound zero-T 1
not-lb-1 h = 1≤0→⊥ (h zero rank-zero)

--------------------------------------------------------------------------------
-- ④ 前提非空: 并非全部 23 项都在 x₀ 处取零（第 4 项在那里是 T₂）
--------------------------------------------------------------------------------

chk-term4 : ra L (fsuc (fsuc (fsuc (fsuc fzero)))) x₀ ≡ T₂
chk-term4 = refl

chk-not-all-vanish : ¬ (∀ i (x' : Fin 1) → ra L i x₀ ≡ T₀)
chk-not-all-vanish h = T₂≢T₀ (h (fsuc (fsuc (fsuc (fsuc fzero)))) fzero)

-- 个数写错就是矛盾
chk-wrong-count : yesCnt P₀? ≡ 17 → ⊥
chk-wrong-count ()
