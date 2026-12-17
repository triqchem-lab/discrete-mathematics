{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegFrobInvClassify where

open import Data.Bool using (Bool)
open import Data.Product using (_,_)
open import Data.Fin using () renaming (zero to fzero; suc to fsuc)
open import Relation.Nullary.Decidable.Core using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.State27 using (State27; decEqState27)
open import Sovereign.Logic.Relation27 using (Rel27)
open import Sovereign.Logic.TransInv27 using (diffRel27; relDiff27)
open import Sovereign.Logic.FrobInv27 using (orbitFun→diff; diff→orbitFun)

-- 差集 D = {(0,1,0)}，关系 R = R_D。它平移不变（每个 s 恰有一个 t 使 t − s ∈ D，真格 27 个），
-- 但不 Frobenius 不变（见 NegFrobInvSingle）。
D : State27 → Bool
D d = isYes (decEqState27 d (fzero , fsuc fzero , fzero))

R : Rel27
R = diffRel27 D

-- 错误的断言：不带「Frobenius 不变」这个前提，声称 R 等于由「原点行在 11 个轨道上的值」造出的关系。
-- 原点行在 010 所在轨道上的值为 true，造出来的差集是整条轨道 {010, 210, 110}（真格 81 个），
-- 与 R（真格 27 个）不等 → 内核整表计算必须报否。正确版本 trans-frob-inv-classify 以 FrobInv27 R 为前提。
wrong-classify : diffRel27 (orbitFun→diff (diff→orbitFun (relDiff27 R))) ≡ R
wrong-classify = refl
