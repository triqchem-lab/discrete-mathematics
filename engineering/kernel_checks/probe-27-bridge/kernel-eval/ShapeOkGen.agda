{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- -- 探针（预期失败）：从 F27Copies.ok-gen-all 读出第三个合取项。
-- 预期（2026-12-16）：exit=42，UnsolvedMetaVariables 与 UnsolvedConstraints，报错把 ok-gen N N2 的
-- 范式整个打出来（三千多行）。也就是说 ok-gen N N2 对变元 N 归约不出「a ∧ b」的形状，
-- 命题层不能直接从 ok-gen-all 取合取项。
-- 另一种写法是假阳性：goal 写成 true ≡ true、用 ∧-fst _ _ h 去证会「通过」——
-- 因为 true ∧ ?y 可归约成 ?y，元变量直接取 ?y := ok-gen N N2。
-- 运行（2026-12-16 的读数见 README「kernel-eval」一节）：
-- agda --no-write-interfaces -i src -i engineering/kernel_checks/probe-27-bridge/kernel-eval
--     engineering/kernel_checks/probe-27-bridge/kernel-eval/ShapeOkGen.agda
module ShapeOkGen where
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
∧-fst : ∀ x y → (x ∧ y) ≡ true → x ≡ true
∧-fst x y h with x | y | h
... | true  | true  | _  = refl
... | true  | false | ()
... | false | _     | ()

∧-snd : ∀ x y → (x ∧ y) ≡ true → y ≡ true
∧-snd x y h with x | y | h
... | true  | true  | _  = refl
... | true  | false | ()
... | false | _     | ()

-- 猜测第 3 个合取项的形状：in-span? (rep N) ((rep N)²) N ≡ true
guess3 :
  ∀ N N2 → ok-gen N N2 ≡ true →
  in-span? (span-rep N N2) (mm₃ (span-rep N N2) (span-rep N N2)) N ≡ true
guess3 N N2 h = ∧-fst _ _ (∧-snd _ _ (∧-snd _ _ h))
