{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegFieldCtrlIncNoWrap where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Fin using (toℕ)
open import Data.Vec using ([]; _∷_)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Logic.Tryte729Split using (vec→fin)
open import Sovereign.Logic.TryteIsaField using (incCtrl₃)

-- 错误的断言：控制字段 (2,2,2) 加 1 得到 27（不回绕）。控制字段只有 3 位，满 27 归零。
-- Logic.TryteIsaFieldTable.inc27-toℕ：增量与「加 1 模 27」一致。内核必须报否，恰好一个 [UnequalTerms]。
no-wrap : toℕ (vec→fin 3 (incCtrl₃ (T₂ ∷ T₂ ∷ T₂ ∷ []))) ≡ 27
no-wrap = refl
