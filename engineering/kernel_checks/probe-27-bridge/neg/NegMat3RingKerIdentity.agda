{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegMat3RingKerIdentity where

open import Data.Bool using (true)
open import Data.Bool.ListAction using (any)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (I₃)
open import Sovereign.Logic.Mat3Ring using (ker?; cands)

-- 错误的断言：单位矩阵的候选表里有一个非零核向量。
-- 真相：I₃ 把每个非零向量送到它自己，所以 ker? I₃ v 对全部 30 个候选都是 false，any … 是 false。
--       内核必须算出 false ≡ true 并报否——这说明「det = 0 ⇒ 有非零核向量」的全枚举不是空转：
--       可逆矩阵身上确实找不到核向量。
wrong-ker-identity : any (ker? I₃) (cands I₃) ≡ true
wrong-ker-identity = refl
