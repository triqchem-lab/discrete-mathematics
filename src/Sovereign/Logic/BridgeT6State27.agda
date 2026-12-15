{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.BridgeT6State27
-- T6Vec 6 ≅ State27 × State27 的集合双射（不是 27×27 转移关系）。
-- 依赖只用 T6CayleyVec（0 postulate / 0 REWRITE），不导入含 3 条 postulate 的 T6.agda。
-- Agda 模块名不允许 `_` 后接数字，故用 BridgeT6State27（对应派工单中的 BridgeT6_27 名字语义）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.BridgeT6State27 where

open import Data.Vec using (Vec; []; _∷_)
open import Data.Fin using (Fin)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Synthesis.Homotopy.T6CayleyVec using (T6Vec)
open import Sovereign.Logic.State27 using (State27)

t6Vec6-to-pair27 : T6Vec 6 → State27 × State27
t6Vec6-to-pair27 (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []) = (a , b , c) , (d , e , f)

pair27-to-t6Vec6 : State27 × State27 → T6Vec 6
pair27-to-t6Vec6 ((a , b , c) , (d , e , f)) =
  a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []

t6Vec6-pair27-round : ∀ v → pair27-to-t6Vec6 (t6Vec6-to-pair27 v) ≡ v
t6Vec6-pair27-round (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []) = refl

pair27-t6Vec6-round : ∀ p → t6Vec6-to-pair27 (pair27-to-t6Vec6 p) ≡ p
pair27-t6Vec6-round ((a , b , c) , (d , e , f)) = refl

-- 范围声明：这里只有集合双射；没有定义 State27 × State27 上的转移关系。
pair27-size : State27 × State27 → (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3)
pair27-size p = p
