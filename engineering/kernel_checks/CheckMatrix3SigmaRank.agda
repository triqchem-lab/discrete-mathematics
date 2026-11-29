{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3SigmaRank —— M34 独立检查件（Matrix3SigmaRankGF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② M28 的 Laderman 片块表: Σ 秩 ≤ 31（由 Σ-rank）且 Σ 秩 = 31（内核计算）; 30 片拼不出;
--   ③ 一个一片的小 Pieces: Σ 秩 = 1 ≤ 1; 零片的 Pieces 不存在;
--   ④ 和与秩的小引理在具体值上的读法。
module CheckMatrix3SigmaRank where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Data.Empty using (⊥)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_; ⊕-identityʳ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; oneIf)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBudgetGF3 using (Pieces)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (ρL; pieces-laderman)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3SigmaRankGF3

open Pieces using (ℓ; rv; own; assemble)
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

chk-Σ-rank : ∀ N {r} (a : Fin r → Pos 3 → Trit) (pc : Pieces 3 N r a) → Σℕ (λ t → rk (rankF (matP a t))) ≤ N
chk-Σ-rank = Σ-rank

chk-laderman-Σrk : Σℕ (λ t → rk (rankF (matP (ra ρL) t))) ≡ 31
chk-laderman-Σrk = laderman-Σrk

chk-laderman-30 : Pieces 3 30 23 (ra ρL) → ⊥
chk-laderman-30 = laderman-30→⊥

chk-rk-cong : ∀ {X Y : Mat₃} → (∀ i j → (X i j) ≡ (Y i j)) → rk (rankF X) ≡ rk (rankF Y)
chk-rk-cong = rk-cong

chk-rk-sub : ∀ (X : Mat₃) (u v : Fin 3 → Trit) →
             rk (rankF (λ i j → (X i j) ⊕ ((u i) ⊗ (v j)))) ≤ (rk (rankF X)) + 1
chk-rk-sub = rk-sub

chk-Σℕ-point : ∀ {r} (f : Fin r → ℕ) (t₀ : Fin r) → Σℕ (λ t → (f t) + (δN t t₀)) ≡ (Σℕ f) + 1
chk-Σℕ-point = Σℕ-point

--------------------------------------------------------------------------------
-- ② M28 的 Laderman 片块表
--------------------------------------------------------------------------------

-- Σ 秩 ≤ 31（由 Σ-rank 与 M28 的 31 片）
chk-lad-≤31 : Σℕ (λ t → rk (rankF (matP (ra ρL) t))) ≤ 31
chk-lad-≤31 = Σ-rank 31 (ra ρL) pieces-laderman

-- Σ 秩 = 31（内核计算）
chk-lad-=31 : Σℕ (λ t → rk (rankF (matP (ra ρL) t))) ≡ 31
chk-lad-=31 = refl

--------------------------------------------------------------------------------
-- ③ 一个一片的小 Pieces
--------------------------------------------------------------------------------

-- A1p = e₀ ⊗ e₀（只有一个非零元, 在 (0,0)）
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

one-piece : Pieces 3 1 1 a1
one-piece = record { ℓ = (λ _ → e₀) ; rv = (λ _ → e₀) ; own = (λ _ → fzero) ; assemble = asm }
  where
  asm : ∀ t i j → a1 t (i , j) ≡ sumFin {1} (λ u → (oneIf fzero t) ⊗ ((e₀ i) ⊗ (e₀ j)))
  asm fzero fzero fzero = refl
  asm fzero fzero (fsuc fzero) = refl
  asm fzero fzero (fsuc (fsuc fzero)) = refl
  asm fzero (fsuc fzero) fzero = refl
  asm fzero (fsuc fzero) (fsuc fzero) = refl
  asm fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
  asm fzero (fsuc (fsuc fzero)) fzero = refl
  asm fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
  asm fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

chk-one-Σ : Σℕ (λ t → rk (rankF (matP a1 t))) ≡ 1
chk-one-Σ = refl

chk-one-≤ : Σℕ (λ t → rk (rankF (matP a1 t))) ≤ 1
chk-one-≤ = Σ-rank 1 a1 one-piece

-- 零片的 Pieces 不存在: 否则 Σ-rank 给出 1 ≤ 0
1≤0→⊥ : 1 ≤ 0 → ⊥
1≤0→⊥ ()

fake-zero : Pieces 3 0 1 a1 → ⊥
fake-zero pc = 1≤0→⊥ (≤-trans (≤-reflexive (sym chk-one-Σ)) (Σ-rank 0 a1 pc))

--------------------------------------------------------------------------------
-- ④ 小引理在具体值上的读法
--------------------------------------------------------------------------------

-- 三个 2, 给其中一项加 1: 7 = 3·2 + 1
chk-point : 7 ≡ 7
chk-point = Σℕ-point {3} (λ _ → 2) i₁

chk-δN-eq : δN i₁ i₁ ≡ 1
chk-δN-eq = δN-eq i₁

chk-δN-neq : δN i₁ i₂ ≡ 0
chk-δN-neq = δN-neq i₁ i₂ (λ ())

-- 单位阵再加一片秩一: 秩至多 4
chk-rk-sub-I : rk (rankF (λ i j → (I₃ i j) ⊕ ((e₀ i) ⊗ (e₀ j)))) ≤ (rk (rankF I₃)) + 1
chk-rk-sub-I = rk-sub I₃ e₀ e₀

-- 点态相等（差一个 ⊕ T₀）: 秩相同
chk-rk-cong-I : rk (rankF (λ i j → (I₃ i j) ⊕ T₀)) ≡ rk (rankF I₃)
chk-rk-cong-I = rk-cong (λ i j → lemma i j)
  where
  lemma : ∀ i j → ((I₃ i j) ⊕ T₀) ≡ (I₃ i j)
  lemma i j = ⊕-identityʳ (I₃ i j)
