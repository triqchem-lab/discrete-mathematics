{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankBacktrack —— M49 / M50 / M51 独立检查件（TensorRankBacktrackGF3 / TensorRankLineGF3 / TensorRankLeavesPlaneGF3）, exit=0 即通过。
--   ① 主签名逐字重述: d = 2 的六条回溯条目的界; 引理 drops / rank-pad / rank-pad′ / inj-≤ / line-bound≡ / bt-sound;
--   ② 内核读数（闭项归约）: 轨道 11 的四条候选; path-nth 从最新的一格数起; 两片叶子的 mask（深度 7 的全选、部分掩码的叶子只选后四格）;
--   ③ Laderman 23 项分解限制到六个平面上: 8 / 10 / 11 / 10 / 11 / 12 ≤ 23;
--   ④ 对照: 每个平面上「少一项 ⟹ ⊥」; 直线界读出 3·rk = 3 / 6 / 9;
--   ⑤ M49 的小引理在具体数据上的读数: 同时丢弃两项之后的项数、补零项之后的项数、单射推出的不等式。
module CheckTensorRankBacktrack where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s; _+_; _∸_; _*_)
open import Data.Nat.Properties using (≤-refl; <⇒≱; m≤n⇒m≤1+n)
open import Data.Fin using (Fin; _↑ˡ_; _↑ʳ_) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (suc-injective)
open import Data.Product using (_×_; _,_; Σ)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; rank-slice; SL-sumX)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (RankF; rankF)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3
open RankLE using (ra; rb; rc)
open RankF using (rk)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-V₈ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₈) r → 8 ≤ r
chk-V₈ = V₈-bound

chk-V₁₁ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₁) r → 10 ≤ r
chk-V₁₁ = V₁₁-bound

chk-V₁₃ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₃) r → 11 ≤ r
chk-V₁₃ = V₁₃-bound

chk-V₁₄ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₄) r → 10 ≤ r
chk-V₁₄ = V₁₄-bound

chk-V₁₆ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₆) r → 11 ≤ r
chk-V₁₆ = V₁₆-bound

chk-V₁₇ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₇) r → 12 ≤ r
chk-V₁₇ = V₁₇-bound

chk-tree₁₁ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ zero ε 4
chk-tree₁₁ = tree₁₁

chk-tree₁₄ : BT 4 10 2 ω₁₄ (Pos 3) (Out 3) T₁₄ zero ε 4
chk-tree₁₄ = tree₁₄

-- 一般树上的可靠性: 任何候选集非空、覆盖成立、树闭合, 张量就至少 L 项
chk-bt-sound : ∀ {N L d} (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (n₁ : Fin N) →
  (∀ (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀) → Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))) →
  BT N L d ω Y Z T zero ε N → ∀ r (ρ : RankLE (Fin d) Y Z T r) → L ≤ r
chk-bt-sound {N} {L} {d} ω Y Z T n₁ cov tree r ρ = bt-sound ω Y Z T n₁ cov tree r ρ

chk-drops : ∀ {X Y Z : Set} (T : X → Y → Z → Trit) (k : ℕ) {r : ℕ} (ρ : RankLE X Y Z T r) (f : Fin k → Fin r) →
  (∀ q q′ → f q ≡ f q′ → q ≡ q′) → (∀ q x → ra ρ (f q) x ≡ T₀) → RankLE X Y Z T (r ∸ k)
chk-drops {X} {Y} {Z} T k {r} ρ f inj h = drops T k ρ f inj h

chk-rank-pad : ∀ {X Y Z : Set} (T : X → Y → Z → Trit) {r D : ℕ} (ρ : RankLE X Y Z T r) → RankLE X Y Z T (r + D)
chk-rank-pad {X} {Y} {Z} T {r} {D} ρ = rank-pad T ρ

chk-rank-pad′ : ∀ {X Y Z : Set} (T : X → Y → Z → Trit) {r r′ : ℕ} → r ≤ r′ → RankLE X Y Z T r → RankLE X Y Z T r′
chk-rank-pad′ {X} {Y} {Z} T {r} {r′} h ρ = rank-pad′ T h ρ

chk-inj-≤ : ∀ m n (f : Fin m → Fin n) → (∀ q q′ → f q ≡ f q′ → q ≡ q′) → m ≤ n
chk-inj-≤ = inj-≤

chk-line-bound≡ : ∀ {d} (B : Fin d → Mat₃) (A : Fin 1 → Fin d → Trit) (q : ℕ) →
  (q ≡ (3 * (rk (rankF (par B (A fzero)))))) → ∀ {r : ℕ} →
  RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A c k) ⊗ (ix B k y z))) r → q ≤ r
chk-line-bound≡ {d} B A q h {r} ρ = line-bound≡ B A q h ρ

--------------------------------------------------------------------------------
-- ② 内核读数
--------------------------------------------------------------------------------

-- 轨道 11 的四条候选泛函: (2,0)、(0,1)、(2,1)、(1,1)
chk-ω₁₁₀ : ω₁₁ fzero fzero ≡ T₂
chk-ω₁₁₀ = refl

chk-ω₁₁₁ : ω₁₁ (fsuc fzero) (fsuc fzero) ≡ T₁
chk-ω₁₁₁ = refl

chk-ω₁₁₂ : ω₁₁ (fsuc (fsuc fzero)) fzero ≡ T₂
chk-ω₁₁₂ = refl

chk-ω₁₁₃ : ω₁₁ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ≡ T₁
chk-ω₁₁₃ = refl

-- path-nth 从最新的一格数起: 路径 (1, 0, 0) 的第 2 格（从最新数）是最早的 1
p₃ : BPath 4 3
p₃ = (((ε ▷ (fsuc fzero)) ▷ fzero) ▷ fzero)

chk-path-nth : path-nth p₃ (fsuc (fsuc fzero)) ≡ (fsuc fzero)
chk-path-nth = refl

chk-path-nth′ : path-nth p₃ fzero ≡ fzero
chk-path-nth′ = refl

-- 深度 7 的叶子: mask 全选; 证书从最早一格数起是 [0..6], 内核里倒过来
chk-M₁₁ₗ0-0 : M₁₁ₗ0 fzero ≡ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
chk-M₁₁ₗ0-0 = refl

chk-M₁₁ₗ0-6 : M₁₁ₗ0 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ≡ fzero
chk-M₁₁ₗ0-6 = refl

chk-A₁₁ₗ0 : A₁₁ₗ0 fzero (fsuc fzero) ≡ T₁
chk-A₁₁ₗ0 = refl

-- 部分掩码的叶子: 轨道 14 的叶子 3, 路径 (1,1,1,0,0,0,0), mask 只选后四格（丢掉前三格）
chk-M₁₄ₗ3 : Fin 4 → Fin 7
chk-M₁₄ₗ3 = M₁₄ₗ3

chk-M₁₄ₗ3-0 : M₁₄ₗ3 fzero ≡ (fsuc (fsuc (fsuc fzero)))
chk-M₁₄ₗ3-0 = refl

chk-M₁₄ₗ3-3 : M₁₄ₗ3 (fsuc (fsuc (fsuc fzero))) ≡ fzero
chk-M₁₄ₗ3-3 = refl

-- 这片叶子的直线与 mask 各格的候选正交（证书: 轨道 2, flatten 6）
chk-orth₁₄ₗ3 : ∀ (q : Fin 4) → sumFin (λ k → (A₁₄ₗ3 fzero k) ⊗ (ω₁₄ (path-nth (((((((ε ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₄ₗ3 q)) k)) ≡ T₀
chk-orth₁₄ₗ3 = orth₁₄ₗ3 fzero

--------------------------------------------------------------------------------
-- ③ Laderman 分解限制到六个平面上
--------------------------------------------------------------------------------

ρFT : RankLE Mat₃ (Pos 3) (Out 3) FT 23
ρFT = rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) (λ ν x → at₃ ν x) (rankLE₃→idx 3 23 rank-laderman))

ρV₈ = rank-pull (Fin 2 → Trit) FT (par B₈) ρFT
ρV₁₁ = rank-pull (Fin 2 → Trit) FT (par B₁₁) ρFT
ρV₁₃ = rank-pull (Fin 2 → Trit) FT (par B₁₃) ρFT
ρV₁₄ = rank-pull (Fin 2 → Trit) FT (par B₁₄) ρFT
ρV₁₆ = rank-pull (Fin 2 → Trit) FT (par B₁₆) ρFT
ρV₁₇ = rank-pull (Fin 2 → Trit) FT (par B₁₇) ρFT

chk-laderman₈ : 8 ≤ 23
chk-laderman₈ = V₈-bound 23 ρV₈

chk-laderman₁₁ : 10 ≤ 23
chk-laderman₁₁ = V₁₁-bound 23 ρV₁₁

chk-laderman₁₃ : 11 ≤ 23
chk-laderman₁₃ = V₁₃-bound 23 ρV₁₃

chk-laderman₁₄ : 10 ≤ 23
chk-laderman₁₄ = V₁₄-bound 23 ρV₁₄

chk-laderman₁₆ : 11 ≤ 23
chk-laderman₁₆ = V₁₆-bound 23 ρV₁₆

chk-laderman₁₇ : 12 ≤ 23
chk-laderman₁₇ = V₁₇-bound 23 ρV₁₇

--------------------------------------------------------------------------------
-- ④ 对照
--------------------------------------------------------------------------------

chk-no-7₈ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₈) 7 → ⊥
chk-no-7₈ ρ = <⇒≱ {x = 7} {y = 8} ≤-refl (V₈-bound 7 ρ)

chk-no-9₁₁ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₁) 9 → ⊥
chk-no-9₁₁ ρ = <⇒≱ {x = 9} {y = 10} ≤-refl (V₁₁-bound 9 ρ)

chk-no-10₁₃ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₃) 10 → ⊥
chk-no-10₁₃ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₁₃-bound 10 ρ)

chk-no-9₁₄ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₄) 9 → ⊥
chk-no-9₁₄ ρ = <⇒≱ {x = 9} {y = 10} ≤-refl (V₁₄-bound 9 ρ)

chk-no-10₁₆ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₆) 10 → ⊥
chk-no-10₁₆ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₁₆-bound 10 ρ)

chk-no-11₁₇ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₇) 11 → ⊥
chk-no-11₁₇ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₁₇-bound 11 ρ)

-- 直线界读出 3·rk: 秩 1、2、3 的直线分别是 3、6、9
chk-rk₁₁ₗ0 : (3 * (rk (rankF (par B₁₁ (A₁₁ₗ0 fzero))))) ≡ 3
chk-rk₁₁ₗ0 = refl

chk-rk₈ₗ0 : (3 * (rk (rankF (par B₈ (A₈ₗ0 fzero))))) ≡ 6
chk-rk₈ₗ0 = refl

chk-rk₁₁ₗ1 : (3 * (rk (rankF (par B₁₁ (A₁₁ₗ1 fzero))))) ≡ 9
chk-rk₁₁ₗ1 = refl

-- 部分掩码那片叶子的界是 6: 5 项不存在
chk-no-5₁₄ₗ3 : RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₄ₗ3 c k) ⊗ (T₁₄ k y z))) 5 → ⊥
chk-no-5₁₄ₗ3 ρ = <⇒≱ {x = 5} {y = 6} ≤-refl (hyp₁₄ₗ3 ρ)

--------------------------------------------------------------------------------
-- ⑤ M49 的小引理在具体数据上的读数
--------------------------------------------------------------------------------

-- 零张量上的 3 项零分解
ρ₀ : RankLE (Fin 2) (Pos 3) (Out 3) (λ _ _ _ → T₀) 3
ρ₀ = record { ra = λ i k → T₀ ; rb = λ i y → T₀ ; rc = λ i z → T₀ ; rank-eq = λ x y z → sumFin-zero {3} }

-- 单射 Fin 2 → Fin 3
pair : Fin 2 → Fin 3
pair fzero = fzero
pair (fsuc fzero) = fsuc (fsuc fzero)

pair-inj : ∀ q q′ → pair q ≡ pair q′ → q ≡ q′
pair-inj fzero fzero e = refl
pair-inj fzero (fsuc fzero) ()
pair-inj (fsuc fzero) fzero ()
pair-inj (fsuc fzero) (fsuc fzero) e = suc-injective e

-- 单射 Fin 2 → Fin 3 推出 2 ≤ 3
chk-inj : 2 ≤ 3
chk-inj = inj-≤ 2 3 pair pair-inj

-- 同时丢弃两项（第 0 项与第 2 项）: 剩 3 ∸ 2 = 1 项
chk-drops′ : RankLE (Fin 2) (Pos 3) (Out 3) (λ _ _ _ → T₀) 1
chk-drops′ = drops (λ _ _ _ → T₀) 2 ρ₀ pair pair-inj (λ q x → refl)

-- 补零项: 3 项补到 3 + 2 = 5 项
le₃₅ : 3 ≤ 5
le₃₅ = m≤n⇒m≤1+n (m≤n⇒m≤1+n ≤-refl)

chk-pad : RankLE (Fin 2) (Pos 3) (Out 3) (λ _ _ _ → T₀) 5
chk-pad = rank-pad′ (λ _ _ _ → T₀) le₃₅ ρ₀

-- 补出来的项（指标 3 = 1 ↑ʳ 3）的第一因子恒零
chk-pad-raise : (ra (rank-pad (λ _ _ _ → T₀) {3} {2} ρ₀) (3 ↑ʳ (fsuc fzero)) fzero) ≡ T₀
chk-pad-raise = refl
