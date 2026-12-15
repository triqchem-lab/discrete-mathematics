{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Transition27
-- 27 状态上的确定性转移关系：恒等、Frobenius、三个坐标步进。
-- 复用 State27（双射/可判定相等）、GF27.frobenius、T6CayleyVec.updAt。
-- Frobenius 的 3 个不动点、24 个非不动点与 8 个 3-循环逐个见证；
-- 注意：Frobenius 的 3-循环是有限域 F_{27}/F_3 的 Galois 作用，不是 C8 相位。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Transition27 where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using (≤-refl)
open import Data.Bool using (Bool; true; false; not)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; length; map; filter)
open import Data.List.Properties using (length-map)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (does; isYes; T?)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import Sovereign.Algebra.FieldTower.GF27 using (frobenius; frobenius³-id)
open import Sovereign.Algebra.FieldTower.Intercept
  using (all27; keepIf; _==²⁷_; pin-count; pin-nonbase-count)
open import Sovereign.Synthesis.Homotopy.T6CayleyVec
  using (T6Vec; updAt; updAt-cubed; updAt-differs)
open import Sovereign.Logic.State27
  using (State27; st27-code; st27-decode; decEqState27;
         st27-toGF; gfTo-st27; st27-toGF-gfTo; gfTo-st27-toGF;
         st27-toVec; vecTo-st27; st27-toVec-vecTo; vecTo-st27-toVec)

--------------------------------------------------------------------------------
-- 1. 恒等、Frobenius 与坐标步进
--------------------------------------------------------------------------------

id27 : State27 → State27
id27 s = s

frob27 : State27 → State27
frob27 s = gfTo-st27 (frobenius (st27-toGF s))

frob27-toGF : ∀ s → st27-toGF (frob27 s) ≡ frobenius (st27-toGF s)
frob27-toGF s = st27-toGF-gfTo (frobenius (st27-toGF s))

frob27³ : ∀ s → frob27 (frob27 (frob27 s)) ≡ s
frob27³ s =
  trans (sym (gfTo-st27-toGF (frob27 (frob27 (frob27 s)))))
    (trans (cong gfTo-st27
              (trans (frob27-toGF (frob27 (frob27 s)))
                (trans (cong frobenius (frob27-toGF (frob27 s)))
                  (trans (cong (λ x → frobenius (frobenius x)) (frob27-toGF s))
                    (frobenius³-id (st27-toGF s))))))
      (gfTo-st27-toGF s))

stepAt27 : Fin 3 → State27 → State27
stepAt27 j s = vecTo-st27 (updAt j (st27-toVec s))

stepAt27-vec : ∀ j s → st27-toVec (stepAt27 j s) ≡ updAt j (st27-toVec s)
stepAt27-vec j s = vecTo-st27-toVec (updAt j (st27-toVec s))

stepAt27³ : ∀ j s → stepAt27 j (stepAt27 j (stepAt27 j s)) ≡ s
stepAt27³ j s =
  trans (sym (st27-toVec-vecTo (stepAt27 j (stepAt27 j (stepAt27 j s)))))
    (trans (cong vecTo-st27 eq) (st27-toVec-vecTo s))
  where
    eq : st27-toVec (stepAt27 j (stepAt27 j (stepAt27 j s))) ≡ st27-toVec s
    eq =
      trans (stepAt27-vec j (stepAt27 j (stepAt27 j s)))
        (trans (cong (updAt j) (stepAt27-vec j (stepAt27 j s)))
          (trans (cong (λ z → updAt j (updAt j z)) (stepAt27-vec j s))
            (updAt-cubed j (st27-toVec s))))

stepAt27-differs : ∀ j s → stepAt27 j s ≢ s
stepAt27-differs j s e =
  updAt-differs j (st27-toVec s)
    (trans (sym (stepAt27-vec j s)) (cong st27-toVec e))

--------------------------------------------------------------------------------
-- 2. 转移关系（恒等 / Frobenius / 三个坐标步进的关系化）
--------------------------------------------------------------------------------

data Trans27 : State27 → State27 → Set where
  via-id : ∀ s → Trans27 s s
  via-frob : ∀ s → Trans27 s (frob27 s)
  via-step0 : ∀ s → Trans27 s (stepAt27 fzero s)
  via-step1 : ∀ s → Trans27 s (stepAt27 (fsuc fzero) s)
  via-step2 : ∀ s → Trans27 s (stepAt27 (fsuc (fsuc fzero)) s)

private
  from-yes : ∀ {s t} → (t ≡ s) → Trans27 s t
  from-yes {s} {t} e = subst (λ x → Trans27 s x) (sym e) (via-id s)

  from-frob : ∀ {s t} → (t ≡ frob27 s) → Trans27 s t
  from-frob {s} {t} e = subst (λ x → Trans27 s x) (sym e) (via-frob s)

  from-step0 : ∀ {s t} → (t ≡ stepAt27 fzero s) → Trans27 s t
  from-step0 {s} {t} e = subst (λ x → Trans27 s x) (sym e) (via-step0 s)

  from-step1 : ∀ {s t} → (t ≡ stepAt27 (fsuc fzero) s) → Trans27 s t
  from-step1 {s} {t} e = subst (λ x → Trans27 s x) (sym e) (via-step1 s)

  from-step2 : ∀ {s t} → (t ≡ stepAt27 (fsuc (fsuc fzero)) s) → Trans27 s t
  from-step2 {s} {t} e = subst (λ x → Trans27 s x) (sym e) (via-step2 s)

  no-trans : ∀ {s t} → t ≢ s → t ≢ frob27 s →
             t ≢ stepAt27 fzero s →
             t ≢ stepAt27 (fsuc fzero) s →
             t ≢ stepAt27 (fsuc (fsuc fzero)) s →
             Trans27 s t → ⊥
  no-trans ne nef ne0 ne1 ne2 (via-id _) = ne refl
  no-trans ne nef ne0 ne1 ne2 (via-frob _) = nef refl
  no-trans ne nef ne0 ne1 ne2 (via-step0 _) = ne0 refl
  no-trans ne nef ne0 ne1 ne2 (via-step1 _) = ne1 refl
  no-trans ne nef ne0 ne1 ne2 (via-step2 _) = ne2 refl

decTrans27 : ∀ (s t : State27) → Dec (Trans27 s t)
decTrans27 s t with decEqState27 t s
... | yes e = yes (from-yes e)
... | no ne with decEqState27 t (frob27 s)
...   | yes e = yes (from-frob e)
...   | no nef with decEqState27 t (stepAt27 fzero s)
...     | yes e = yes (from-step0 e)
...     | no ne0 with decEqState27 t (stepAt27 (fsuc fzero) s)
...       | yes e = yes (from-step1 e)
...       | no ne1 with decEqState27 t (stepAt27 (fsuc (fsuc fzero)) s)
...         | yes e = yes (from-step2 e)
...         | no ne2 = no (no-trans ne nef ne0 ne1 ne2)

--------------------------------------------------------------------------------
-- 3. Frobenius：3 个不动点、24 个非不动点（复用 GF27/Intercept 枚举）
--------------------------------------------------------------------------------

frob27-fixed-count : length (keepIf (λ x → frobenius x ==²⁷ x) all27) ≡ 3
frob27-fixed-count = pin-count

frob27-nonfixed-count : length (keepIf (λ x → not (frobenius x ==²⁷ x)) all27) ≡ 24
frob27-nonfixed-count = pin-nonbase-count

frob27-fixed-0 : frob27 (fzero , fzero , fzero) ≡ (fzero , fzero , fzero)
frob27-fixed-0 = refl

frob27-fixed-1 : frob27 (fsuc fzero , fzero , fzero) ≡ (fsuc fzero , fzero , fzero)
frob27-fixed-1 = refl

frob27-fixed-2 : frob27 (fsuc (fsuc fzero) , fzero , fzero)
               ≡ (fsuc (fsuc fzero) , fzero , fzero)
frob27-fixed-2 = refl

--------------------------------------------------------------------------------
-- 4. 8 个 Frobenius 3-循环的逐个见证
--------------------------------------------------------------------------------

record Cycle27 : Set where
  constructor cycle27
  field
    first second third : State27
    step1 : frob27 first ≡ second
    step2 : frob27 second ≡ third
    step3 : frob27 third ≡ first
    ne12 : first ≢ second
    ne23 : second ≢ third
    ne31 : third ≢ first

f0 f1 f2 : Fin 3
f0 = fzero
f1 = fsuc fzero
f2 = fsuc (fsuc fzero)

frob27-cycle1 : Cycle27
frob27-cycle1 = cycle27
  (f0 , f0 , f1) (f1 , f1 , f1) (f1 , f2 , f1)
  refl refl refl (λ ()) (λ ()) (λ ())

frob27-cycle2 : Cycle27
frob27-cycle2 = cycle27
  (f0 , f0 , f2) (f2 , f2 , f2) (f2 , f1 , f2)
  refl refl refl (λ ()) (λ ()) (λ ())

frob27-cycle3 : Cycle27
frob27-cycle3 = cycle27
  (f0 , f1 , f0) (f2 , f1 , f0) (f1 , f1 , f0)
  refl refl refl (λ ()) (λ ()) (λ ())

frob27-cycle4 : Cycle27
frob27-cycle4 = cycle27
  (f0 , f1 , f1) (f0 , f2 , f1) (f2 , f0 , f1)
  refl refl refl (λ ()) (λ ()) (λ ())

frob27-cycle5 : Cycle27
frob27-cycle5 = cycle27
  (f0 , f1 , f2) (f1 , f0 , f2) (f0 , f2 , f2)
  refl refl refl (λ ()) (λ ()) (λ ())

frob27-cycle6 : Cycle27
frob27-cycle6 = cycle27
  (f0 , f2 , f0) (f1 , f2 , f0) (f2 , f2 , f0)
  refl refl refl (λ ()) (λ ()) (λ ())

frob27-cycle7 : Cycle27
frob27-cycle7 = cycle27
  (f1 , f0 , f1) (f2 , f1 , f1) (f2 , f2 , f1)
  refl refl refl (λ ()) (λ ()) (λ ())

frob27-cycle8 : Cycle27
frob27-cycle8 = cycle27
  (f1 , f1 , f2) (f2 , f0 , f2) (f1 , f2 , f2)
  refl refl refl (λ ()) (λ ()) (λ ())
