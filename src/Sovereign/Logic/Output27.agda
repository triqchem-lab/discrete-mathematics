{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Output27
-- 27 状态上的三值输出函数（State27 → Fin 3）类型与显式实例。
-- 给出常值、三个坐标投影与可判定性；3^27 函数空间计数不在本模块声称已证。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Output27 where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Properties using (length-map)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Sovereign.Logic.State27
  using (State27; st27-code; st27-decode; st27-decode-code)

Output27 : Set
Output27 = State27 → Fin 3

constOutput27 : Fin 3 → Output27
constOutput27 v _ = v

proj1Output27 : Output27
proj1Output27 (a , _ , _) = a

proj2Output27 : Output27
proj2Output27 (_ , b , _) = b

proj3Output27 : Output27
proj3Output27 (_ , _ , c) = c

zeroOutput27 : Output27
zeroOutput27 = constOutput27 fzero

oneOutput27 : Output27
oneOutput27 = constOutput27 (fsuc fzero)

zeroOutput27-value : ∀ s → zeroOutput27 s ≡ fzero
zeroOutput27-value s = refl

oneOutput27-value : ∀ s → oneOutput27 s ≡ fsuc fzero
oneOutput27-value s = refl

proj1Output27-value : ∀ a b c → proj1Output27 (a , b , c) ≡ a
proj1Output27-value a b c = refl

proj2Output27-value : ∀ a b c → proj2Output27 (a , b , c) ≡ b
proj2Output27-value a b c = refl

proj3Output27-value : ∀ a b c → proj3Output27 (a , b , c) ≡ c
proj3Output27-value a b c = refl

-- 确定性：输出是状态上的全函数，相同状态给出相同输出。
output-deterministic : ∀ (g : Output27) {s t : State27} → s ≡ t → g s ≡ g t
output-deterministic g refl = refl

-- 输出函数逐点展开列表，长度等于 27 个状态的枚举长度。
outputAll : Output27 → List (Fin 3)
outputAll g = map (λ s → g (st27-decode s)) (Data.List.Base.allFin 27)

outputAll-length : ∀ g → length (outputAll g) ≡ 27
outputAll-length g = trans (length-map (λ s → g (st27-decode s)) (Data.List.Base.allFin 27)) refl

output-eval-length : length (outputAll zeroOutput27) ≡ 27
output-eval-length = outputAll-length zeroOutput27

-- 两个输出函数逐点相等可判定：逐次用 Fin 3 的 _≟_ 比较每个状态上的值。
decOutputsAgree : ∀ (g h : Output27) → Dec (∀ s → g s ≡ h s)
decOutputsAgree g h with all? {P = λ k → g (st27-decode k) ≡ h (st27-decode k)}
                               (λ k → g (st27-decode k) ≟ h (st27-decode k))
... | yes p = yes (λ s → subst (λ z → g z ≡ h z) (st27-decode-code s)
                              (p (st27-code s)))
... | no ¬p = no (λ q → ¬p (λ k → q (st27-decode k)))

-- 负控制：常值输出 zeroOutput27 与 oneOutput27 不相同。
zeroOutput27≢oneOutput27 : ¬ (∀ s → zeroOutput27 s ≡ oneOutput27 s)
zeroOutput27≢oneOutput27 e with e (fzero , fzero , fzero)
... | ()
