{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeSumOf where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-identityʳ; +-suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; ⊕-identityʳ; ⊕-assoc; ⊕-comm)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankProfileGF3 using (≤2-cases)

record SumOf (k : ℕ) (A : Mat₃) : Set where
  field
    ℓ : Fin k → Fin 3 → Trit
    rv : Fin k → Fin 3 → Trit
    isSum : ∀ i j → A i j ≡ sumFin (λ u → (ℓ u i) ⊗ (rv u j))

open SumOf using (ℓ; rv; isSum)

sumOf-0 : ∀ {A : Mat₃} → (∀ i j → A i j ≡ T₀) → SumOf zero A
sumOf-0 h = record { ℓ = λ () ; rv = λ () ; isSum = h }

sumOf-suc : ∀ {k} {A : Mat₃} (u v : Fin 3 → Trit) → SumOf k A → SumOf (suc k) (λ i j → (A i j) ⊕ ((u i) ⊗ (v j)))
-- 片的左右向量单独定义（记录字面量里, 后面字段的期望类型不会代入前面字段的值, 所以等式要单独定型）
ℓsuc rv-suc : ∀ {k} {A : Mat₃} → (Fin 3 → Trit) → (Fin 3 → Trit) → SumOf k A → Fin (suc k) → Fin 3 → Trit
ℓsuc u v s fzero = u
ℓsuc u v s (fsuc x) = ℓ s x
rv-suc u v s fzero = v
rv-suc u v s (fsuc x) = rv s x

isSum-suc : ∀ {k} {A : Mat₃} (u v : Fin 3 → Trit) (s : SumOf k A) →
            ∀ i j → (A i j) ⊕ ((u i) ⊗ (v j)) ≡ sumFin (λ w → (ℓsuc u v s w i) ⊗ (rv-suc u v s w j))
isSum-suc u v s i j =
  trans (cong (λ z → (z) ⊕ ((u i) ⊗ (v j))) (isSum s i j))
        (⊕-comm (sumFin (λ u₁ → (ℓ s u₁ i) ⊗ (rv s u₁ j))) ((u i) ⊗ (v j)))

sumOf-suc u v s = record { ℓ = ℓsuc u v s ; rv = rv-suc u v s ; isSum = isSum-suc u v s }

sumOf-cong : ∀ {k} {A B : Mat₃} → (∀ i j → A i j ≡ B i j) → SumOf k A → SumOf k B
isSum-cong : ∀ {k} {A B : Mat₃} (h : ∀ i j → A i j ≡ B i j) (s : SumOf k A) →
             ∀ i j → B i j ≡ sumFin (λ u → (ℓ s u i) ⊗ (rv s u j))
isSum-cong h s i j = trans (sym (h i j)) (isSum s i j)

sumOf-cong h s = record { ℓ = ℓ s ; rv = rv s ; isSum = isSum-cong h s }

sumOf-pad : ∀ {k} {A : Mat₃} → SumOf k A → SumOf (suc k) A
sumOf-pad {k} {A} s = sumOf-cong (λ i j → ⊕-identityʳ (A i j)) (sumOf-suc (λ _ → T₀) (λ _ → T₀) s)

tailM : ∀ {m} {B : Mat₃} → SumOf (suc m) B → Mat₃
tailM s i j = sumFin (λ x → (ℓ s (fsuc x) i) ⊗ (rv s (fsuc x) j))

sumOf-tail : ∀ {m} {B : Mat₃} (s : SumOf (suc m) B) → SumOf m (tailM s)
isSum-tail : ∀ {m} {B : Mat₃} (s : SumOf (suc m) B) → ∀ i j → tailM s i j ≡ sumFin (λ x → ((ℓ s (fsuc x) i)) ⊗ ((rv s (fsuc x) j)))
isSum-tail s i j = refl

sumOf-tail s = record { ℓ = λ x → ℓ s (fsuc x) ; rv = λ x → rv s (fsuc x) ; isSum = isSum-tail s }

head-tail : ∀ {m} {B : Mat₃} (s : SumOf (suc m) B) → ∀ i j → B i j ≡ (((ℓ s fzero i) ⊗ (rv s fzero j)) ⊕ (tailM s i j))
head-tail s i j = isSum s i j

sumOf-++ : ∀ {k} {m} {A B : Mat₃} → SumOf k A → SumOf m B → SumOf (k + m) (λ i j → (A i j) ⊕ (B i j))
sumOf-++ {k} {zero} {A} {B} sa sb =
  subst (λ n → SumOf n (λ i j → (A i j) ⊕ (B i j))) (sym (+-identityʳ k))
    (sumOf-cong (λ i j → sym (trans (cong (λ z → (A i j) ⊕ z) (isSum sb i j)) (⊕-identityʳ (A i j)))) sa)
sumOf-++ {k} {suc m} {A} {B} sa sb =
  subst (λ n → SumOf n (λ i j → (A i j) ⊕ (B i j))) (sym (+-suc k m))
    (sumOf-cong (λ i j → trans (⊕-assoc (A i j) (tailM sb i j) ((ℓ sb fzero i) ⊗ (rv sb fzero j)))
                        (trans (cong (λ z → (A i j) ⊕ z) (⊕-comm (tailM sb i j) ((ℓ sb fzero i) ⊗ (rv sb fzero j))))
                               (cong (λ z → (A i j) ⊕ z) (sym (isSum sb i j)))))
      (sumOf-suc (ℓ sb fzero) (rv sb fzero) (sumOf-++ {k} {m} {A} {tailM sb} sa (sumOf-tail sb))))

-- 两个秩一片之和: 行列式为零（M29 的 det₃-sum₂ 换成 SumOf 的形状）
det-sumOf2 : ∀ {A : Mat₃} (s : SumOf 2 A) → det₃ A ≡ T₀
det-sumOf2 {A} s =
  trans (det₃-ext (isSum s))
  (trans (det₃-ext (λ i j → cong (λ z → ((ℓ s fzero i) ⊗ (rv s fzero j)) ⊕ z)
                                  (⊕-identityʳ ((ℓ s (fsuc fzero) i) ⊗ (rv s (fsuc fzero) j)))))
         (det₃-sum₂ (ℓ s fzero) (ℓ s (fsuc fzero)) (rv s fzero) (rv s (fsuc fzero))))

-- 至多两片: 行列式为零
det-sumOf≤2 : ∀ {k} {A : Mat₃} → k ≤ 2 → SumOf k A → det₃ A ≡ T₀
det-sumOf≤2 {k} le s with ≤2-cases k le
... | inj₁ refl = det₃-ext (isSum s)
... | inj₂ (inj₁ refl) = det-sumOf2 (sumOf-pad s)
... | inj₂ (inj₂ refl) = det-sumOf2 s

≤1-cases : ∀ k → k ≤ 1 → (k ≡ zero) ⊎ (k ≡ suc zero)
≤1-cases zero _ = inj₁ refl
≤1-cases (suc zero) _ = inj₂ refl
≤1-cases (suc (suc k)) (s≤s ())

-- 至多一片: 每个二阶子式为零
minor-sumOf≤1 : ∀ {k} {A : Mat₃} → k ≤ 1 → SumOf k A → ∀ i k' j l → minor₂ A i k' j l ≡ T₀
minor-sumOf≤1 {k} le s i k' j l with ≤1-cases k le
... | inj₁ refl = minor₂-ext i k' j l (isSum s)
... | inj₂ refl =
  trans (minor₂-ext i k' j l (isSum s))
  (trans (minor₂-ext i k' j l (λ p q → ⊕-identityʳ ((ℓ s fzero p) ⊗ (rv s fzero q))))
         (minor₂-rank₁ (ℓ s fzero) (rv s fzero) i k' j l))
