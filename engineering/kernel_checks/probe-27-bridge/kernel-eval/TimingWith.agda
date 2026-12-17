{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- -- 计时探针：ok-gen 用 with 定型代表元参数的写法，24 个样本（S(N₃) 的非纯量元）。
-- 运行（2026-12-16 的读数见 README「kernel-eval」一节）：
-- agda --no-write-interfaces -i src -i engineering/kernel_checks/probe-27-bridge/kernel-eval
--     engineering/kernel_checks/probe-27-bridge/kernel-eval/TimingWith.agda
module TimingWith where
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
probe : all (λ N → ok-gen N (mm₃ N N)) sample ≡ true
probe = refl
