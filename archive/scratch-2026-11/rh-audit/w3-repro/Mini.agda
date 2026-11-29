module Mini where
open import Data.Nat using (ℕ)
open import Data.Integer using (ℤ; +_; _≡_)
  renaming (_+_ to _+ℤ_; _*_ to _*ℤ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.Integer.Properties
  using (*-distribʳ-+; *-distribˡ-+; *-assoc; *-comm; +-assoc; +-comm)

sq2 : ∀ x y → (x +ℤ y) *ℤ (x +ℤ y) ≡ (x *ℤ x) +ℤ ((x *ℤ y +ℤ x *ℤ y) +ℤ (y *ℤ y))
sq2 x y =
  trans (*-distribˡ-+ (x +ℤ y) x y)
  (trans (cong₂ _+ℤ_ (*-distribʳ-+ x x y) (*-distribʳ-+ y x y))
  (trans (+-assoc (x *ℤ x) (y *ℤ x) (x *ℤ y +ℤ y *ℤ y))
  (trans (cong (λ w → x *ℤ x +ℤ (w +ℤ (x *ℤ y +ℤ y *ℤ y))) (*-comm y x))
         (cong (λ w → x *ℤ x +ℤ w) (sym (+-assoc (x *ℤ y) (x *ℤ y) (y *ℤ y)))))))

postulate
  SQ REST REST' P1f REST'' : ℤ

-- 变体 1: cong + λ（显式签名）
Xa1 : ((SQ *ℤ SQ) +ℤ REST) ≡ ((SQ +ℤ (REST +ℤ REST')) +ℤ REST')
Xa1 = cong (λ w → w +ℤ REST') refl'
  where
  refl' : REST ≡ (REST +ℤ REST')
  refl' = {!!}

-- 变体 2: cong₂ + refl
Xa2 : ((SQ +ℤ REST) +ℤ REST') ≡ (P1f +ℤ (REST'' +ℤ REST'))
Xa2 h = h
