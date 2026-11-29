{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3PiecesOf —— M35 独立检查件（Matrix3PiecesOfGF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② piecesOf 在一项的例子上: 拼出来的片与上一件检查件里手写的一片逐项相同（左右向量、所属的项; 内核计算）;
--   ③ ★★★ 真实分解的 Σ 秩 ≥ 27: Laderman 分解上 27 ≤ Σ 秩 ≤ 31; 与 M34 的「= 31」合起来, 两头都取到;
--   ④ 负对照: 26 片的 Pieces 拼不出 Laderman 的首因子（第二条路线: 由 Σ 秩夹在 27 与 26 之间）。
module CheckMatrix3PiecesOf where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Nat.Properties using (≤-refl; ≤-trans; <⇒≱)
open import Data.Empty using (⊥)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBudgetGF3 using (Pieces)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (ρL; pieces-laderman)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3SigmaRankGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3PiecesOfGF3

open Pieces using (own) renaming (ℓ to ℓP; rv to rvP)
open RankLE using (ra)

i₀ i₁ i₂ : Fin 3
i₀ = fzero
i₁ = fsuc fzero
i₂ = fsuc (fsuc fzero)

e₀ : Fin 3 → Trit
e₀ = I₃ i₀

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-pieces-cons : ∀ {k N r} {a : Fin r → Pos 3 → Trit} (a₀ : Pos 3 → Trit) (s : SumOf k (λ i j → a₀ (i , j))) (pc : Pieces 3 N r a) →
                  Pieces 3 (k + N) (suc r) (consA a₀ a)
chk-pieces-cons = pieces-cons

chk-piecesOf : ∀ {r} (k : Fin r → ℕ) (a : Fin r → Pos 3 → Trit) → (∀ t → SumOf (k t) (matP a t)) → Pieces 3 (Σℕ k) r a
chk-piecesOf = piecesOf

chk-Σ-rank-budget : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) → 27 ≤ Σℕ (λ t → rk (rankF (matP (ra ρ) t)))
chk-Σ-rank-budget = Σ-rank-budget

chk-Σ-between : ∀ N {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) (pc : Pieces 3 N r (ra ρ)) →
                (27 ≤ Σℕ (λ t → rk (rankF (matP (ra ρ) t)))) × (Σℕ (λ t → rk (rankF (matP (ra ρ) t))) ≤ N)
chk-Σ-between = Σ-between

chk-lad-between : (27 ≤ Σℕ (λ t → rk (rankF (matP (ra ρL) t)))) × (Σℕ (λ t → rk (rankF (matP (ra ρL) t))) ≤ 31)
chk-lad-between = laderman-Σrk-between

--------------------------------------------------------------------------------
-- ② piecesOf 在一项的例子上
--------------------------------------------------------------------------------

-- A1p = e₀ ⊗ e₀（只在 (0,0) 非零）, a1 只有一项
A1p : Pos 3 → Trit
A1p (fzero , fzero) = T₁
A1p (fzero , fsuc fzero) = T₀
A1p (fzero , fsuc (fsuc fzero)) = T₀
A1p (fsuc fzero , fzero) = T₀
A1p (fsuc fzero , fsuc fzero) = T₀
A1p (fsuc fzero , fsuc (fsuc fzero)) = T₀
A1p (fsuc (fsuc fzero) , fzero) = T₀
A1p (fsuc (fsuc fzero) , fsuc fzero) = T₀
A1p (fsuc (fsuc fzero) , fsuc (fsuc fzero)) = T₀

a1 : Fin 1 → Pos 3 → Trit
a1 _ = A1p

-- 每项给 rankF 的分解（k t = rk (a t)）, 拼成一片的 Pieces
p1 : Pieces 3 (Σℕ (λ t → rk (rankF (matP a1 t)))) 1 a1
p1 = piecesOf (λ t → rk (rankF (matP a1 t))) a1 (λ t → upper (rankF (matP a1 t)))

-- 片数是 1, 片属于第 0 项, 左右向量都是 e₀（内核计算）
chk-p1-N : Σℕ (λ t → rk (rankF (matP a1 t))) ≡ 1
chk-p1-N = refl

chk-p1-own : (own p1) fzero ≡ fzero
chk-p1-own = refl

chk-p1-ℓ : ∀ i → (ℓP p1) fzero i ≡ (e₀ i)
chk-p1-ℓ fzero = refl
chk-p1-ℓ (fsuc fzero) = refl
chk-p1-ℓ (fsuc (fsuc fzero)) = refl

chk-p1-rv : ∀ j → (rvP p1) fzero j ≡ (e₀ j)
chk-p1-rv fzero = refl
chk-p1-rv (fsuc fzero) = refl
chk-p1-rv (fsuc (fsuc fzero)) = refl

-- M34 的 Σ-rank 在它上面给出 1 ≤ 1。（Σ-between 的下界 27 只对真实分解的首因子说, a1 不是; 这里不用它。）
chk-p1-Σ : Σℕ (λ t → rk (rankF (matP a1 t))) ≤ 1
chk-p1-Σ = Σ-rank 1 a1 p1

--------------------------------------------------------------------------------
-- ③ Laderman 分解: 27 ≤ Σ 秩 ≤ 31, 且 Σ 秩 = 31
--------------------------------------------------------------------------------

chk-lad-≥27 : 27 ≤ Σℕ (λ t → rk (rankF (matP (ra ρL) t)))
chk-lad-≥27 = Σ-rank-budget ρL

chk-lad-≤31 : Σℕ (λ t → rk (rankF (matP (ra ρL) t))) ≤ 31
chk-lad-≤31 = Σ-rank 31 (ra ρL) pieces-laderman

chk-lad-=31 : Σℕ (λ t → rk (rankF (matP (ra ρL) t))) ≡ 31
chk-lad-=31 = refl

-- 真的下界不是 27: 内核算出 31, 所以对 Laderman 分解, 27 ≤ Σ 秩 这一条是松的
chk-lad-slack : 27 + 4 ≡ 31
chk-lad-slack = refl

--------------------------------------------------------------------------------
-- ④ 负对照: 26 片拼不出 Laderman 的首因子（由 Σ 秩夹在 27 与 26 之间）
--------------------------------------------------------------------------------

fake-lad-26 : Pieces 3 26 23 (ra ρL) → ⊥
fake-lad-26 pc = <⇒≱ {x = 26} {y = 27} (s≤s ≤-refl) (≤-trans (proj₁ (Σ-between 26 ρL pc)) (proj₂ (Σ-between 26 ρL pc)))
