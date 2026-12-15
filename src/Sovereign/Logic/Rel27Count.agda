{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Rel27Count
-- 一般 27×27 Bool 关系空间的基数：Rel27 ≅ Fin (2 ^ 729)。
-- 复用：
--   · Data.Fin.Base.funToFin / finToFun 与 Data.Fin.Properties 的往返
--     （(Fin m → Fin n) ≅ Fin (n ^ m)）；
--   · Data.Vec.Properties.lookup∘tabulate / tabulate∘lookup / tabulate-cong；
--   · (2 ^ 27) ^ 27 ≡ 2 ^ 729 由内核直接归约（refl）。
-- 不含 funext：结构往返按本库惯例写成 Vec 等式或点态等式（同 GF3Count）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Rel27Count where

open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc; _*_; _^_)
open import Data.Vec using (Vec; tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Base using (funToFin; finToFun; combine)
open import Data.Fin.Properties using (funToFin-finToFin; finToFun-funToFin)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; trans; cong; cong₂; sym; subst)

open import Sovereign.Logic.Relation27 using (Rel27)

--------------------------------------------------------------------------------
-- 1. Bool ≅ Fin 2 与 funToFin 的同余
--------------------------------------------------------------------------------

boolToFin : Bool → Fin 2
boolToFin false = fzero
boolToFin true  = fsuc fzero

finToBool : Fin 2 → Bool
finToBool fzero = false
finToBool (fsuc _) = true

fin-bool-round : ∀ k → boolToFin (finToBool k) ≡ k
fin-bool-round fzero = refl
fin-bool-round (fsuc fzero) = refl
fin-bool-round (fsuc (fsuc ()))

bool-fin-round : ∀ b → finToBool (boolToFin b) ≡ b
bool-fin-round false = refl
bool-fin-round true  = refl

combine-cong : ∀ {m n} {i i' : Fin m} {j j' : Fin n} →
  i ≡ i' → j ≡ j' → combine i j ≡ combine i' j'
combine-cong refl refl = refl

funToFin-cong : ∀ {m n} {f g : Fin m → Fin n} →
  (∀ i → f i ≡ g i) → funToFin {m} {n} f ≡ funToFin {m} {n} g
funToFin-cong {zero} {n} _ = refl
funToFin-cong {suc m} {n} h =
  combine-cong (h fzero) (funToFin-cong {m} {n} (λ i → h (fsuc i)))

--------------------------------------------------------------------------------
-- 2. Rel27 → 行编码 (Fin (2 ^ 27))
--------------------------------------------------------------------------------

rel27ToRows : Rel27 → Fin 27 → Fin (2 ^ 27)
rel27ToRows R i =
  funToFin {m = 27} {n = 2} (λ j → boolToFin (lookup (lookup R i) j))

rowsToRel27 : (Fin 27 → Fin (2 ^ 27)) → Rel27
rowsToRel27 g =
  tabulate (λ i → tabulate (λ j →
    finToBool (finToFun {m = 2} {n = 27} (g i) j)))

lookup-rowsToRel27 : ∀ g i j →
  lookup (lookup (rowsToRel27 g) i) j ≡ finToBool (finToFun {m = 2} {n = 27} (g i) j)
lookup-rowsToRel27 g i j =
  trans (cong (λ row → lookup row j)
          (lookup∘tabulate (λ i' → tabulate (λ j' → finToBool (finToFun {m = 2} {n = 27} (g i') j'))) i))
    (lookup∘tabulate (λ j' → finToBool (finToFun {m = 2} {n = 27} (g i) j')) j)

rows-rel27-round : ∀ R → rowsToRel27 (rel27ToRows R) ≡ R
rows-rel27-round R =
  trans (tabulate-cong step1) (tabulate∘lookup R)
  where
    step1 : ∀ i →
      tabulate (λ j → finToBool (finToFun {m = 2} {n = 27} (rel27ToRows R i) j))
      ≡ lookup R i
    step1 i =
      trans (tabulate-cong (λ j →
              cong finToBool (finToFun-funToFin {m = 27} {n = 2}
                (λ j' → boolToFin (lookup (lookup R i) j')) j)))
        (trans (tabulate-cong (λ j → bool-fin-round (lookup (lookup R i) j)))
               (tabulate∘lookup (lookup R i)))

rowsToRel27-cong : ∀ {g h : Fin 27 → Fin (2 ^ 27)} →
  (∀ i → g i ≡ h i) → rowsToRel27 g ≡ rowsToRel27 h
rowsToRel27-cong e =
  tabulate-cong (λ i →
    tabulate-cong (λ j →
      cong (λ z → finToBool (finToFun {m = 2} {n = 27} z j)) (e i)))

rel27-rows-round : ∀ g i → rel27ToRows (rowsToRel27 g) i ≡ g i
rel27-rows-round g i =
  trans (funToFin-cong {m = 27} {n = 2}
          (λ j → cong boolToFin (lookup-rowsToRel27 g i j)))
    (trans (funToFin-cong {m = 27} {n = 2}
             (λ j → fin-bool-round (finToFun {m = 2} {n = 27} (g i) j)))
      (funToFin-finToFin {m = 27} {n = 2} (g i)))

--------------------------------------------------------------------------------
-- 3. 外层编码：Rel27 ≅ Fin ((2 ^ 27) ^ 27) 与 Fin (2 ^ 729)
--------------------------------------------------------------------------------

rel27ToFinRaw : Rel27 → Fin ((2 ^ 27) ^ 27)
rel27ToFinRaw R = funToFin {m = 27} {n = 2 ^ 27} (rel27ToRows R)

finRawToRel27 : Fin ((2 ^ 27) ^ 27) → Rel27
finRawToRel27 k = rowsToRel27 (finToFun {m = 2 ^ 27} {n = 27} k)

rel27-finRaw-round : ∀ R → finRawToRel27 (rel27ToFinRaw R) ≡ R
rel27-finRaw-round R =
  trans (rowsToRel27-cong (λ i → finToFun-funToFin {m = 27} {n = 2 ^ 27} (rel27ToRows R) i))
        (rows-rel27-round R)

finRaw-rel27-round : ∀ k i → rel27ToRows (finRawToRel27 k) i ≡ finToFun {m = 2 ^ 27} {n = 27} k i
finRaw-rel27-round k i = rel27-rows-round (finToFun {m = 2 ^ 27} {n = 27} k) i

-- 指数算术：((2 ^ 27) ^ 27) ≡ 2 ^ 729（内核直接归约）。
rel27-card-exponent : ((2 ^ 27) ^ 27) ≡ 2 ^ 729
rel27-card-exponent = refl

-- 最终类型：Rel27 与 Fin (2 ^ 729) 之间的编码（经指数等式搬运）。
rel27ToFin : Rel27 → Fin (2 ^ 729)
rel27ToFin R = subst (λ n → Fin n) rel27-card-exponent (rel27ToFinRaw R)

finToRel27 : Fin (2 ^ 729) → Rel27
finToRel27 k = finRawToRel27 (subst (λ n → Fin n) (sym rel27-card-exponent) k)

rel27-fin-round : ∀ R → finToRel27 (rel27ToFin R) ≡ R
rel27-fin-round R = rel27-finRaw-round R

fin-rel27-round : ∀ k i →
  rel27ToRows (finToRel27 k) i ≡
  finToFun {m = 2 ^ 27} {n = 27} (subst (λ n → Fin n) (sym rel27-card-exponent) k) i
fin-rel27-round k i =
  rel27-rows-round (finToFun {m = 2 ^ 27} {n = 27}
    (subst (λ n → Fin n) (sym rel27-card-exponent) k)) i
