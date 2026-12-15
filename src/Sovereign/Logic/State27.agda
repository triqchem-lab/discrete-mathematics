{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.State27
-- 27 状态载体 = Fin 3 × Fin 3 × Fin 3，对应 F₃³ ≅ F₂₇ 的元素集（作为集合）。
--
-- 线性索引约定（同证书/张量读法）：lin27(x,y,z) = 9·x + 3·y + z。
-- 本模块只建立载体与编码双射；不把 27×27 称为转移关系，也不带入 736 轨道/坏平面结论。
-- 依赖白名单：Base.Trit、Algebra.FieldTower.GF27、Synthesis.Homotopy.T6CayleyVec。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.State27 where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Nat.Properties using (≤-refl; +-assoc; *-suc)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Fin using (Fin; combine; remQuot; toℕ)
  renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine; toℕ-combine; _≟_)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Product.Properties using (≡-dec)
open import Relation.Nullary using (Dec)
import Data.Fin.Properties as FinP

open import Sovereign.Base.Trit
  using (Trit; T₀; T₁; T₂; tritToFin3; fin3ToTrit;
         tr-to-f3-to-tr; f3-to-tr-to-f3)
open import Sovereign.Algebra.FieldTower.GF27 using (GF27)
open import Sovereign.Synthesis.Homotopy.T6CayleyVec using (T6Vec)

--------------------------------------------------------------------------------
-- 1. 状态类型；lin27 = 9x + 3y + z 与 Fin 27 的双射
--------------------------------------------------------------------------------

State27 : Set
State27 = Fin 3 × Fin 3 × Fin 3

lin27 : State27 → ℕ
lin27 (a , b , c) = 9 * toℕ a + 3 * toℕ b + toℕ c

-- 编解码：st27-code (a,b,c) = combine a (combine b c)，对应十进制 9a+3b+c 的
-- 三进制编码；与 lin27 的相等由 toℕ-combine 给出。
st27-code : State27 → Fin 27
st27-code (a , b , c) = combine a (combine b c)

st27-decode : Fin 27 → State27
st27-decode k =
  let q = remQuot {3} 9 k
      r = remQuot {3} 3 (proj₂ q)
  in (proj₁ q , proj₁ r , proj₂ r)

st27-decode-code : ∀ s → st27-decode (st27-code s) ≡ s
st27-decode-code (a , b , c) =
  trans (cong (λ z → (proj₁ z , (proj₁ (remQuot {3} 3 (proj₂ z)) ,
                               proj₂ (remQuot {3} 3 (proj₂ z)))))
              (remQuot-combine {n = 3} {k = 9} a (combine b c)))
        (cong (λ z → (a , z))
              (cong₂ (λ x y → (x , y)) (cong proj₁ e2) (cong proj₂ e2)))
  where
    e2 = remQuot-combine {n = 3} {k = 3} b c

st27-code-decode : ∀ k → st27-code (st27-decode k) ≡ k
st27-code-decode k =
  trans (cong (λ z → combine (proj₁ (remQuot {3} 9 k)) z)
              (combine-remQuot {n = 3} 3 (proj₂ (remQuot {3} 9 k))))
        (combine-remQuot {n = 3} 9 k)

-- 线性索引的十进制读数与编码一致。
lin-assoc : ∀ x y z → (9 * x + 3 * y) + z ≡ 9 * x + (3 * y + z)
lin-assoc x y z = +-assoc (9 * x) (3 * y) z

st27-lin27-toℕ : ∀ s → lin27 s ≡ toℕ (st27-code s)
st27-lin27-toℕ (a , b , c) =
  trans (lin-assoc (toℕ a) (toℕ b) (toℕ c))
    (trans (cong (λ x → 9 * toℕ a + x)
                 (sym (toℕ-combine {m = 3} {n = 3} b c)))
      (sym (toℕ-combine {m = 3} {n = 9} a (combine b c))))


-- 可判定相等：组装 Fin 3 的可判定相等（三次 _≟_ 的乘积判定）。
decEqState27 : ∀ (s t : State27) → Dec (s ≡ t)
decEqState27 = ≡-dec (FinP._≟_) (≡-dec (FinP._≟_) (FinP._≟_))

--------------------------------------------------------------------------------
-- 2. 与 GF27、T6Vec 3 的双射
--------------------------------------------------------------------------------

st27-toGF : State27 → GF27
st27-toGF (a , b , c) = (fin3ToTrit a , fin3ToTrit b , fin3ToTrit c)

gfTo-st27 : GF27 → State27
gfTo-st27 (a , b , c) = (tritToFin3 a , tritToFin3 b , tritToFin3 c)

st27-toGF-gfTo : ∀ s → st27-toGF (gfTo-st27 s) ≡ s
st27-toGF-gfTo (a , b , c) =
  cong₂ (λ x y → (x , y)) (tr-to-f3-to-tr a)
    (cong₂ (λ x y → (x , y)) (tr-to-f3-to-tr b) (tr-to-f3-to-tr c))

gfTo-st27-toGF : ∀ s → gfTo-st27 (st27-toGF s) ≡ s
gfTo-st27-toGF (a , b , c) =
  cong₂ (λ x y → (x , y)) (f3-to-tr-to-f3 a)
    (cong₂ (λ x y → (x , y)) (f3-to-tr-to-f3 b) (f3-to-tr-to-f3 c))

st27-toVec : State27 → T6Vec 3
st27-toVec (a , b , c) = a ∷ b ∷ c ∷ []

vecTo-st27 : T6Vec 3 → State27
vecTo-st27 (a ∷ b ∷ c ∷ []) = a , b , c

st27-toVec-vecTo : ∀ s → vecTo-st27 (st27-toVec s) ≡ s
st27-toVec-vecTo (a , b , c) = refl

vecTo-st27-toVec : ∀ v → st27-toVec (vecTo-st27 v) ≡ v
vecTo-st27-toVec (a ∷ b ∷ c ∷ []) = refl
