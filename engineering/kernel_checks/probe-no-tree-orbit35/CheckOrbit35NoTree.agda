{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- Orbit35 no-tree prototype. This is an isolated check module, not a library module.
-- It constructs BT from shared subspace types and a fuel-decreasing search; it must not import Heavy35 Parts.
module CheckOrbit35NoTree where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; m≤m+n; +-suc; _≤?_)
open import Data.Fin using (Fin; toℕ; fromℕ; fromℕ<; inject₁) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Sovereign.Base.Trit using (Trit; T₀; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (rank-ix)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
  using (BPath; ε; _▷_; path-nth; BT; leaf′; node; bt-sound; kids; kids-tab; upto; emb)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3
open import Orbit35NoTreeLineData

--------------------------------------------------------------------------------
-- Finite candidate lookup and a compact selector for the positions in a path.
--------------------------------------------------------------------------------

lookupProof : ∀ {N s} (Sel : Fin s → Fin N) (i : Fin N) →
              Maybe (Σ (Fin s) (λ q → Sel q ≡ i))
lookupProof {s = zero} Sel i = nothing
lookupProof {s = suc s} Sel i with i ≟ Sel fzero | lookupProof (λ q → Sel (fsuc q)) i
... | yes e | _ = just (fzero , sym e)
... | no _ | nothing = nothing
... | no _ | just (q , e) = just (fsuc q , e)

countMatches : ∀ {N j s} (p : BPath N j) (Sel : Fin s → Fin N) → ℕ
countMatches ε Sel = zero
countMatches (p ▷ i) Sel with lookupProof Sel i
... | nothing = countMatches p Sel
... | just _ = suc (countMatches p Sel)

record Picks {N j s} (p : BPath N j) (Sel : Fin s → Fin N) (m : ℕ) : Set where
  constructor picks
  field
    pos : Fin m → Fin j
    tag : Fin m → Fin s
    pos-inj : ∀ q q′ → pos q ≡ pos q′ → q ≡ q′
    match : ∀ q → Sel (tag q) ≡ path-nth p (pos q)
open Picks

picksFromSlot : ∀ {N j s} (p : BPath N j) (Sel : Fin s → Fin N) → Picks p Sel (countMatches p Sel)
picksFromSlot ε Sel = picks (λ ()) (λ ()) (λ ()) (λ ())
picksFromSlot (p ▷ i) Sel with lookupProof Sel i
... | nothing =
  picks (λ q → fsuc (pos (picksFromSlot p Sel) q))
    (tag (picksFromSlot p Sel))
    (λ q q′ e → pos-inj (picksFromSlot p Sel) q q′ (suc-injective e))
    (λ q → match (picksFromSlot p Sel) q)
... | just (t , e) =
  picks
    (λ { fzero → fzero ; (fsuc q) → fsuc (pos (picksFromSlot p Sel) q) })
    (λ { fzero → t ; (fsuc q) → tag (picksFromSlot p Sel) q })
    (λ { fzero fzero e′ → refl
       ; fzero (fsuc q′) ()
       ; (fsuc q) fzero ()
       ; (fsuc q) (fsuc q′) e′ →
           cong fsuc (pos-inj (picksFromSlot p Sel) q q′ (suc-injective e′)) })
    (λ { fzero → e ; (fsuc q) → match (picksFromSlot p Sel) q })

--------------------------------------------------------------------------------
-- Compact leaf classification: first qualifying shared plane or line block.
--------------------------------------------------------------------------------

planeLeaf : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) (i : Fin 13) →
  12 ≤ countMatches p (planeSel i) + planeHB i →
  BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
planeLeaf p b i h =
  leaf′ (planeA i) (Picks.pos pk) (Picks.pos-inj pk)
    (λ q → planeSel i (Picks.tag pk q))
    (λ q → sym (Picks.match pk q))
    (λ c q → planeOrth i (Picks.tag pk q) c)
    (planeHB i) (planeHyp i) h
  where
    pk = picksFromSlot p (planeSel i)

tryPlane : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) (i : Fin 13) →
  Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b)
tryPlane {j} p b i with 12 ≤? (countMatches p (planeSel i) + planeHB i)
... | no _ = nothing
... | yes h = just (planeLeaf p b i h)

lineLeaf : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) (i : Fin 6) →
  12 ≤ countMatches p (lineSel i) + lineHB i →
  BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lineLeaf p b i h =
  leaf′ (lineA i) (Picks.pos pk) (Picks.pos-inj pk)
    (λ q → lineSel i (Picks.tag pk q))
    (λ q → sym (Picks.match pk q))
    (λ { fzero → λ q → lineOrth i (Picks.tag pk q) })
    (lineHB i) (lineHyp i) h
  where
    pk = picksFromSlot p (lineSel i)

tryLine : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) (i : Fin 6) →
  Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b)
tryLine {j} p b i with 12 ≤? (countMatches p (lineSel i) + lineHB i)
... | no _ = nothing
... | yes h = just (lineLeaf p b i h)

orbit35AllFin : (n : ℕ) → List (Fin n)
orbit35AllFin zero = []
orbit35AllFin (suc n) = fzero ∷ map fsuc (orbit35AllFin n)

firstJustWith : ∀ {A B : Set} → List A → (A → Maybe B) → Maybe B
firstJustWith [] f = nothing
firstJustWith (x ∷ xs) f with f x
... | just y = just y
... | nothing = firstJustWith xs f

findLeaf : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) →
  Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b)
findLeaf p b with firstJustWith (orbit35AllFin 13) (tryPlane p b)
... | just t = just t
... | nothing = firstJustWith (orbit35AllFin 6) (tryLine p b)

--------------------------------------------------------------------------------
-- Fuelled constructor. If search is incomplete at fuel=1, root construction returns nothing.
--------------------------------------------------------------------------------

buildKids : (n : ℕ) (P : Fin (suc n) → Set) →
            (∀ q → Maybe (P q)) → Maybe (kids n P)
buildKids zero P run with run fzero
... | just x = just x
... | nothing = nothing
buildKids (suc n) P run with run (fromℕ (suc n)) | buildKids n (λ q → P (inject₁ q)) (λ q → run (inject₁ q))
... | just x | just xs = just (x , xs)
... | nothing | _ = nothing
... | just _ | nothing = nothing

parent-expand : ∀ (j f : ℕ) → suc j + suc (suc f) ≡ suc (suc (suc (j + f)))
parent-expand j f = trans (+-suc (suc j) (suc f)) (cong (λ n → suc (suc n)) (+-suc j f))

node-height : ∀ {j f} → suc j + suc (suc f) ≡ 12 → suc (suc j) < 12
node-height {j} {f} h =
  subst (λ n → suc (suc (suc j)) ≤ n) (trans (sym (parent-expand j f)) h)
    (s≤s (s≤s (s≤s (m≤m+n j f))))

fuel-step : ∀ {j f} → suc j + suc (suc f) ≡ 12 → suc (suc j) + suc f ≡ 12
fuel-step {j} {f} h = trans (sym (+-suc (suc j) (suc f))) h

childBT : ∀ {j} (p : BPath 13 j) (i : Fin 13) → Fin (suc (toℕ i)) → Set
childBT {j = j} p i q = BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅
  (suc j) (p ▷ (emb i q)) (suc (toℕ (emb i q)))

buildChild : ∀ {j} (fuel : ℕ) (p : BPath 13 j) (i : Fin 13) →
             suc j + fuel ≡ 12 →
             Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) (p ▷ i) (suc (toℕ i)))
buildChild zero p i h = findLeaf (p ▷ i) (suc (toℕ i))
buildChild (suc zero) p i h = findLeaf (p ▷ i) (suc (toℕ i))
buildChild {j} (suc (suc f)) p i h with findLeaf (p ▷ i) (suc (toℕ i))
... | just t = just t
... | nothing with buildKids (toℕ i) (childBT (p ▷ i) i)
     (λ q → buildChild (suc f) (p ▷ i) (emb i q) (fuel-step h))
...   | nothing = nothing
...   | just ks = just (upto (node-height h) ks)

rootP : Fin 13 → Set
rootP i = BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ i) (suc (toℕ i))

rootKids : Maybe (kids 12 rootP)
rootKids = buildKids 12 rootP (λ i → buildChild 11 ε i refl)

rootBuild : Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13)
rootBuild with rootKids
... | nothing = nothing
... | just ks = just (node (s≤s (s≤s z≤n)) (λ i h → kids-tab 12 rootP ks i))

rootHasTree : rootBuild ≢ nothing
rootHasTree ()

getTree : ∀ {A : Set} (m : Maybe A) → m ≢ nothing → A
getTree (just x) _ = x
getTree nothing h = ⊥-elim (h refl)

tree₃₅-no-tree : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13
tree₃₅-no-tree = getTree rootBuild rootHasTree

V₃₅-bound-no-tree : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) r → 12 ≤ r
V₃₅-bound-no-tree r ρ = bt-sound ω₃₅ (Pos 3) (Out 3) T₃₅ fzero cov₃₅ tree₃₅-no-tree r (rank-ix B₃₅ ρ)
