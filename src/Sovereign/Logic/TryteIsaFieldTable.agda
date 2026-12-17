{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.TryteIsaFieldTable
-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-tryte729/gen_trytefield.py 生成（2026-12-17）。
-- Logic.TryteIsaField 里与数值有关的定理，每一行 refl 都是内核对一个具体状态的直接计算：
--   ★★ inc27-toℕ        27 个控制字段的数字串：进位链与「加 1 模 27」一致（状态空间穷尽，所以枚举是证明）
--   ★★ inc27-toℕᶠ       推论：对每个 Fin 27 都成立
--   ★★ field-codeᵢ-incⱼ  哪个字段加了 1，只有哪个字段的编码变；变的那一个就是它自己的增量（16 条）
--   ★★ inc-toℕ          各字段的增量与算术增量一致（4 条）
-- 生成前先在 Python 里按同一定义对账（同一脚本）。
module Sovereign.Logic.TryteIsaFieldTable where

open import Data.Nat using (suc; _%_)
open import Data.Fin using (toℕ)
open import Data.Vec using ([]; _∷_)
open import Data.Product using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Logic.Tryte729Split
  using (Tryte₆; vec→fin; fin→vec; fin→vec-vec→fin; vec→fin-fin→vec; trite→fin; inc729; incTryte)
open import Sovereign.Logic.Tryte729Table using (inc729-toℕᶠ; incTryte-inc729)
open import Sovereign.Logic.TryteIsaField

-- ★★ 控制字段的进位链与「加 1 模 27」一致（27 个数字串全枚举）
inc27-toℕ : ∀ c → toℕ (inc27 (vec→fin 3 c)) ≡ suc (toℕ (vec→fin 3 c)) % 27

inc27-toℕ (T₀ ∷ T₀ ∷ T₀ ∷ []) = refl
inc27-toℕ (T₀ ∷ T₀ ∷ T₁ ∷ []) = refl
inc27-toℕ (T₀ ∷ T₀ ∷ T₂ ∷ []) = refl
inc27-toℕ (T₀ ∷ T₁ ∷ T₀ ∷ []) = refl
inc27-toℕ (T₀ ∷ T₁ ∷ T₁ ∷ []) = refl
inc27-toℕ (T₀ ∷ T₁ ∷ T₂ ∷ []) = refl
inc27-toℕ (T₀ ∷ T₂ ∷ T₀ ∷ []) = refl
inc27-toℕ (T₀ ∷ T₂ ∷ T₁ ∷ []) = refl
inc27-toℕ (T₀ ∷ T₂ ∷ T₂ ∷ []) = refl
inc27-toℕ (T₁ ∷ T₀ ∷ T₀ ∷ []) = refl
inc27-toℕ (T₁ ∷ T₀ ∷ T₁ ∷ []) = refl
inc27-toℕ (T₁ ∷ T₀ ∷ T₂ ∷ []) = refl
inc27-toℕ (T₁ ∷ T₁ ∷ T₀ ∷ []) = refl
inc27-toℕ (T₁ ∷ T₁ ∷ T₁ ∷ []) = refl
inc27-toℕ (T₁ ∷ T₁ ∷ T₂ ∷ []) = refl
inc27-toℕ (T₁ ∷ T₂ ∷ T₀ ∷ []) = refl
inc27-toℕ (T₁ ∷ T₂ ∷ T₁ ∷ []) = refl
inc27-toℕ (T₁ ∷ T₂ ∷ T₂ ∷ []) = refl
inc27-toℕ (T₂ ∷ T₀ ∷ T₀ ∷ []) = refl
inc27-toℕ (T₂ ∷ T₀ ∷ T₁ ∷ []) = refl
inc27-toℕ (T₂ ∷ T₀ ∷ T₂ ∷ []) = refl
inc27-toℕ (T₂ ∷ T₁ ∷ T₀ ∷ []) = refl
inc27-toℕ (T₂ ∷ T₁ ∷ T₁ ∷ []) = refl
inc27-toℕ (T₂ ∷ T₁ ∷ T₂ ∷ []) = refl
inc27-toℕ (T₂ ∷ T₂ ∷ T₀ ∷ []) = refl
inc27-toℕ (T₂ ∷ T₂ ∷ T₁ ∷ []) = refl
inc27-toℕ (T₂ ∷ T₂ ∷ T₂ ∷ []) = refl

-- ★★ 推论：对每个 Fin 27 都成立（任何一个 k 都是某个数字串的编码）
inc27-toℕᶠ : ∀ k → toℕ (inc27 k) ≡ suc (toℕ k) % 27
inc27-toℕᶠ k =
  trans (trans (sym (cong toℕ (cong inc27 (vec→fin-fin→vec 3 k))))
               (inc27-toℕ (fin→vec 3 k)))
        (cong (λ z → suc (toℕ z) % 27) (vec→fin-fin→vec 3 k))

-- inc27 作用在「某个数字串的编码」上，就是那个数字串自己加 1
inc27-vec : ∀ c → inc27 (vec→fin 3 c) ≡ vec→fin 3 (incCtrl₃ c)
inc27-vec c = cong (λ z → vec→fin 3 (incCtrl₃ z)) (fin→vec-vec→fin 3 c)


-- ★★ inc₁：第 1 个字段加 1——只有它自己的编码变，变的正是它自己的增量
field-code₁-inc₁ : ∀ w → field-code₁ (inc₁ w) ≡ inc729 (field-code₁ w)
field-code₁-inc₁ w =
  trans (cong (λ z → trite→fin (proj₁ z)) (fields-inc₁ w))
    (incTryte-inc729 (tryte₁ w))

field-code₂-inc₁ : ∀ w → field-code₂ (inc₁ w) ≡ field-code₂ w
field-code₂-inc₁ w = cong (λ z → trite→fin (proj₁ (proj₂ z))) (fields-inc₁ w)

field-code₃-inc₁ : ∀ w → field-code₃ (inc₁ w) ≡ field-code₃ w
field-code₃-inc₁ w = cong (λ z → trite→fin (proj₁ (proj₂ (proj₂ z)))) (fields-inc₁ w)

field-codeC-inc₁ : ∀ w → field-codeC (inc₁ w) ≡ field-codeC w
field-codeC-inc₁ w = cong (λ z → vec→fin 3 (proj₂ (proj₂ (proj₂ z)))) (fields-inc₁ w)


-- ★★ inc₂：第 2 个字段加 1——只有它自己的编码变，变的正是它自己的增量
field-code₁-inc₂ : ∀ w → field-code₁ (inc₂ w) ≡ field-code₁ w
field-code₁-inc₂ w = cong (λ z → trite→fin (proj₁ z)) (fields-inc₂ w)

field-code₂-inc₂ : ∀ w → field-code₂ (inc₂ w) ≡ inc729 (field-code₂ w)
field-code₂-inc₂ w =
  trans (cong (λ z → trite→fin (proj₁ (proj₂ z))) (fields-inc₂ w))
    (incTryte-inc729 (tryte₂ w))

field-code₃-inc₂ : ∀ w → field-code₃ (inc₂ w) ≡ field-code₃ w
field-code₃-inc₂ w = cong (λ z → trite→fin (proj₁ (proj₂ (proj₂ z)))) (fields-inc₂ w)

field-codeC-inc₂ : ∀ w → field-codeC (inc₂ w) ≡ field-codeC w
field-codeC-inc₂ w = cong (λ z → vec→fin 3 (proj₂ (proj₂ (proj₂ z)))) (fields-inc₂ w)


-- ★★ inc₃：第 3 个字段加 1——只有它自己的编码变，变的正是它自己的增量
field-code₁-inc₃ : ∀ w → field-code₁ (inc₃ w) ≡ field-code₁ w
field-code₁-inc₃ w = cong (λ z → trite→fin (proj₁ z)) (fields-inc₃ w)

field-code₂-inc₃ : ∀ w → field-code₂ (inc₃ w) ≡ field-code₂ w
field-code₂-inc₃ w = cong (λ z → trite→fin (proj₁ (proj₂ z))) (fields-inc₃ w)

field-code₃-inc₃ : ∀ w → field-code₃ (inc₃ w) ≡ inc729 (field-code₃ w)
field-code₃-inc₃ w =
  trans (cong (λ z → trite→fin (proj₁ (proj₂ (proj₂ z)))) (fields-inc₃ w))
    (incTryte-inc729 (tryte₃ w))

field-codeC-inc₃ : ∀ w → field-codeC (inc₃ w) ≡ field-codeC w
field-codeC-inc₃ w = cong (λ z → vec→fin 3 (proj₂ (proj₂ (proj₂ z)))) (fields-inc₃ w)


-- ★★ incCtrl：第 4 个字段加 1——只有它自己的编码变，变的正是它自己的增量
field-code₁-incCtrl : ∀ w → field-code₁ (incCtrl w) ≡ field-code₁ w
field-code₁-incCtrl w = cong (λ z → trite→fin (proj₁ z)) (fields-incCtrl w)

field-code₂-incCtrl : ∀ w → field-code₂ (incCtrl w) ≡ field-code₂ w
field-code₂-incCtrl w = cong (λ z → trite→fin (proj₁ (proj₂ z))) (fields-incCtrl w)

field-code₃-incCtrl : ∀ w → field-code₃ (incCtrl w) ≡ field-code₃ w
field-code₃-incCtrl w = cong (λ z → trite→fin (proj₁ (proj₂ (proj₂ z)))) (fields-incCtrl w)

field-codeC-incCtrl : ∀ w → field-codeC (incCtrl w) ≡ inc27 (field-codeC w)
field-codeC-incCtrl w =
  trans (cong (λ z → vec→fin 3 (proj₂ (proj₂ (proj₂ z)))) (fields-incCtrl w))
    (sym (inc27-vec (ctrl w)))


-- ★★ 各字段的增量与算术增量一致
inc₁-toℕ : ∀ w → toℕ (field-code₁ (inc₁ w)) ≡ suc (toℕ (field-code₁ w)) % 729
inc₁-toℕ w = trans (cong toℕ (field-code₁-inc₁ w)) (inc729-toℕᶠ (field-code₁ w))

inc₂-toℕ : ∀ w → toℕ (field-code₂ (inc₂ w)) ≡ suc (toℕ (field-code₂ w)) % 729
inc₂-toℕ w = trans (cong toℕ (field-code₂-inc₂ w)) (inc729-toℕᶠ (field-code₂ w))

inc₃-toℕ : ∀ w → toℕ (field-code₃ (inc₃ w)) ≡ suc (toℕ (field-code₃ w)) % 729
inc₃-toℕ w = trans (cong toℕ (field-code₃-inc₃ w)) (inc729-toℕᶠ (field-code₃ w))

incCtrl-toℕ : ∀ w → toℕ (field-codeC (incCtrl w)) ≡ suc (toℕ (field-codeC w)) % 27
incCtrl-toℕ w = trans (cong toℕ (field-codeC-incCtrl w)) (inc27-toℕᶠ (field-codeC w))
