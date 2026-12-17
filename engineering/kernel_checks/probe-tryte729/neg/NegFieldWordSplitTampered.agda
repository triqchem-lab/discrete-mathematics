{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegFieldWordSplitTampered where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Fin renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_,_)
open import Data.Vec using ([]; _∷_)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Logic.TryteIsaField

-- 错误的断言：字 w0 的第 2 个字段（码 242）拆出的「赞」是 (2,1)（真值是 (2,2)：242 = 26·9 + 8）。
-- Logic.TryteIsaField.word-split：每个 tryte 字段各自按 4+2 拆分（Logic.Tryte729Split.split729）。内核必须报否，恰好一个 [UnequalTerms]。
w0 : Word₂₁
w0 = T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []

wrong-split : word-split w0 ≡ ((((fzero , (fsuc fzero , fzero , fsuc (fsuc fzero))) , (fzero , fsuc fzero)) , ((fzero , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc fzero)) , ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))) , (fsuc (fsuc fzero) , fzero , fsuc fzero))
wrong-split = refl
