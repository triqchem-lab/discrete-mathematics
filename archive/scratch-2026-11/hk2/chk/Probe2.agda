{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module Probe2 where
open import Sovereign.Base.Trit using (Trit)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

perm₁ : ∀ {X Y Z} → (X → Y → Z → Trit) → Y → Z → X → Trit
perm₁ T y z x = T x y z

perm₁′ : ∀ {X Y Z} → (X → Y → Z → Trit) → Y → Z → X → Trit
perm₁′ T = λ y z x → T x y z

perm₁′′ : ∀ {X Y Z} → (X → Y → Z → Trit) → Y → Z → X → Trit
perm₁′′ {X} {Y} {Z} T y z x = T x y z

q : ∀ {X Y Z} → (X → Y → Z → Trit) → Y → Z → X → Trit
q T y z x = T x y z

r : ∀ {X Y Z} (T : X → Y → Z → Trit) (y : Y) (z : Z) (x : X) → Trit
r T y z x = T x y z
