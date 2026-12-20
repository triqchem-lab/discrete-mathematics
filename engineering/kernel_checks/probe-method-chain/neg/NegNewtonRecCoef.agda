{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegNewtonRecCoef where
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ)
import Data.Integer as ℤm
open import Data.Product using (_,_; _×_; ∃; ∃₂; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
import Sovereign.Foundation.Eisenstein as E
import Sovereign.Algebra.FieldTower.GF27 as G27
import Sovereign.Algebra.FieldTower.GF9 as G9
import Sovereign.Algebra.FieldTower.FrobeniusIter as F
import Sovereign.Algebra.RingTheory.NewtonIdentity as N2
import Sovereign.Algebra.RingTheory.DiscriminantMatch as D
import Sovereign.Application.Problems.BSD.BSD_L3 as B
import Sovereign.Application.Problems.RH.Witness as W
import Sovereign.Application.Problems.RH.WeilRigidity as WR
import Sovereign.Application.Problems.RH.NoNormT0Even as N
open N.NoNormPrelude using (pow3; dub)
import Sovereign.Application.Problems.RH.WitnessViaFrobenius as M4
import Sovereign.Application.Problems.RH.BoundaryFrobenius as M5
import Sovereign.Foundation.Gaussian as GI
import Sovereign.Application.Problems.RH.BoundarySquare as S
import Sovereign.Application.Problems.RH.EigenPowerNorm as EP
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
import Sovereign.Algebra.GF9FrobeniusC4 as C4
import Sovereign.Logic.State27 as S27
import Sovereign.Logic.Transition27 as T27
import Sovereign.Algebra.FieldTower.FrobIterC4 as C4B
import Sovereign.Logic.FrobIterBridge27 as FB
one two three four six seven : ℕ
one = suc zero
two = suc one
three = suc two
four = suc three
six = suc (suc four)
seven = suc (suc (suc four))

-- 篡改点（内核的报错必须落在这一段里）
chk-newton-3-5 : N2.traceSumℤ (+ 3) (+ 5) 4 ≡ (+ 7) ℤm.* N2.traceSumℤ (+ 3) (+ 5) (suc two) ℤm.- ((+ 3) ℤm.* (+ 5)) ℤm.* N2.traceSumℤ (+ 3) (+ 5) two
chk-newton-3-5 = N2.newton-rec (+ 3) (+ 5) two

-- 与检查件里的 chk-newton-3-5 只差一个子项。为什么为假: 递推系数是 α + β = 8, 不是 7（生成器已断言）。
