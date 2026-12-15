{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Output27Count
-- 27 状态上的三值输出函数空间计数：Output27 ≅ Fin (3 ^ 27)。
-- 复用 GF3Count 的 fromFun/toFun 双射 (Fin d → Trit) ≅ Fin (3^d)，以及
-- State27 的 st27-code/st27-decode 双射和 Trit/Fin 3 转换。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Output27Count where

open import Data.Nat using (ℕ; zero; suc; _^_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Sovereign.Base.Trit
  using (Trit; T₀; T₁; T₂;
         tritToFin3; fin3ToTrit; tr-to-f3-to-tr; f3-to-tr-to-f3)
open import Sovereign.Logic.State27
  using (State27; st27-code; st27-decode; st27-decode-code; st27-code-decode)
open import Sovereign.Logic.Output27 using (Output27)
open import Sovereign.Algebra.LinearAlgebra.GF3Count
  using (fromFun; toFun; fromFun-toFun; toFun-fromFun)
open import Sovereign.Algebra.LinearAlgebra.GF3BasisCount using (fromFun-cong)

--------------------------------------------------------------------------------
-- 1. Output27 ↔ (Fin 27 → Trit)
--------------------------------------------------------------------------------

outputToTritFun : Output27 → (Fin 27 → Trit)
outputToTritFun g k = fin3ToTrit (g (st27-decode k))

tritFunToOutput : (Fin 27 → Trit) → Output27
tritFunToOutput f s = tritToFin3 (f (st27-code s))

output-trit-round : ∀ g s → tritFunToOutput (outputToTritFun g) s ≡ g s
output-trit-round g s =
  trans (cong (λ x → tritToFin3 (fin3ToTrit (g x))) (st27-decode-code s))
        (f3-to-tr-to-f3 (g s))

trit-output-round : ∀ f k → outputToTritFun (tritFunToOutput f) k ≡ f k
trit-output-round f k =
  trans (cong fin3ToTrit (cong (λ x → tritToFin3 (f x)) (st27-code-decode k)))
        (tr-to-f3-to-tr (f k))

--------------------------------------------------------------------------------
-- 2. Output27 ↔ Fin (3^27)
--------------------------------------------------------------------------------

outputToFin : Output27 → Fin (3 ^ 27)
outputToFin g = fromFun 27 (outputToTritFun g)

finToOutput : Fin (3 ^ 27) → Output27
finToOutput k = tritFunToOutput (toFun 27 k)

output-fin-round : ∀ k → outputToFin (finToOutput k) ≡ k
output-fin-round k =
  trans (fromFun-cong 27
          (outputToTritFun (tritFunToOutput (toFun 27 k)))
          (toFun 27 k)
          (λ i → trit-output-round (toFun 27 k) i))
        (fromFun-toFun 27 k)

fin-output-round : ∀ g s → finToOutput (outputToFin g) s ≡ g s
fin-output-round g s =
  trans (cong (λ t → tritToFin3 t)
          (toFun-fromFun 27 (outputToTritFun g) (st27-code s)))
        (output-trit-round g s)

-- 计数陈述：输出函数空间与 Fin (3^27) 双射。
output-count : Output27 → Fin (3 ^ 27)
output-count = outputToFin

output-count-inverse : Fin (3 ^ 27) → Output27
output-count-inverse = finToOutput
