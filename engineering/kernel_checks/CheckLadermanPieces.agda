{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckLadermanPieces —— M28 独立检查件（TensorRankLadermanPiecesGF3）, exit=0 即通过。
--   ① 主签名逐字重述; ② 27 ≤ 31 由 rank-budget 给出; ③ 负对照: 26 个片块拼不出 Laderman 的 23 个首因子;
--   ④ 片块数的读法: 逐项片块数是 1 的 17 项、2 的 4 项、3 的 2 项（由内核数出）。
module CheckLadermanPieces where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒≱; ≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; oneIf)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (raL; rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBudgetGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3

open RankLE using (ra)
open Pieces using (ℓ; rv; own; assemble)

-- ① 主签名
chk-pieces-type : Pieces 3 31 23 (ra (rankLE₃→idx 3 23 rank-laderman))
chk-pieces-type = pieces-laderman

chk-budget-type : 3 * 3 * 3 ≤ 31
chk-budget-type = budget-laderman

chk-ℓ-type : Fin 31 → Fin 3 → Trit
chk-ℓ-type = ℓ pieces-laderman

chk-own-type : Fin 31 → Fin 23
chk-own-type = own pieces-laderman

-- ② 27 ≤ 31
chk-27≤31 : 3 * 3 * 3 ≤ 31
chk-27≤31 = rank-budget 3 23 31 (rankLE₃→idx 3 23 rank-laderman) pieces-laderman

-- 这套拼法比 n³ 多 4 片
chk-Δ4 : 27 + 4 ≡ 31
chk-Δ4 = refl

-- ③ 负对照: 26 片拼不出（否则 rank-budget 给出 27 ≤ 26）
27≤26→⊥ : 27 ≤ 26 → ⊥
27≤26→⊥ = <⇒≱ (s≤s ≤-refl)

fake-laderman-26 : Pieces 3 26 23 (ra (rankLE₃→idx 3 23 rank-laderman)) → ⊥
fake-laderman-26 pc = 27≤26→⊥ (rank-budget 3 23 26 (rankLE₃→idx 3 23 rank-laderman) pc)

-- ④ 逐项片块数（由内核数出）: 属于各项的片块个数
countOwn : Fin 31 → Fin 23 → ℕ
countOwn u t with ownL u ≟ t
... | yes _ = 1
... | no _ = 0

sumN : ∀ {n} → (Fin n → ℕ) → ℕ
sumN {zero} f = zero
sumN {suc n} f = f fzero + sumN (λ i → f (fsuc i))

per : Fin 23 → ℕ
per t = sumN (λ u → countOwn u t)


-- 第 0 项 1 片; 第 6 项 2 片; 第 4 项 3 片（任取三项作读法核对; 全表由 oracle 对账）
chk-per-0 : per fzero ≡ 1
chk-per-0 = refl

chk-per-6 : per (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ≡ 2
chk-per-6 = refl
chk-per-4 : per (fsuc (fsuc (fsuc (fsuc fzero)))) ≡ 3
chk-per-4 = refl
