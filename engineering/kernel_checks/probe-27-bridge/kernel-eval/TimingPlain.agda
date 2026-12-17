{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- -- 计时探针：同一个函数体，代表元参数直接代入（不用 with），同样的 24 个样本。
-- 两种写法在 24 个样本上用时相同（含约 3 秒的依赖加载）。
-- 运行（2026-12-16 的读数见 README「kernel-eval」一节）：
-- agda --no-write-interfaces -i src -i engineering/kernel_checks/probe-27-bridge/kernel-eval
--     engineering/kernel_checks/probe-27-bridge/kernel-eval/TimingPlain.agda
module TimingPlain where
open import Data.Bool using (Bool; true; false; _∧_; not)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; map; filterᵇ)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3 using (N₃; N²₃)
open import Sovereign.Logic.F27Copies using
  (Trip3; all-trip; ns-trip; scalar?; span-par; span-rep-param; span-rep; ok-gen
  ; no-eigᵐ; span-distinct?; in-span?)

sample : List Mat₃
sample = map (span-par N₃ N²₃) ns-trip
-- ok-gen 的函数体，显式给出代表元参数
ok-gen-at : Mat₃ → Mat₃ → Trip3 → Bool
ok-gen-at N N2 s =
  let R  = span-par N N2 s
      R2 = mm₃ R R
  in all (λ s → no-eigᵐ (span-par N N2 s)) ns-trip ∧
     span-distinct? N N2 ∧
     in-span? R R2 N ∧ in-span? R R2 N2 ∧ in-span? N N2 R2


-- 直接代入：参数是没求值的表达式
ok-gen-plain : Mat₃ → Mat₃ → Bool
ok-gen-plain N N2 = ok-gen-at N N2 (span-rep-param N N2)

probe : all (λ N → ok-gen-plain N (mm₃ N N)) sample ≡ true
probe = refl
