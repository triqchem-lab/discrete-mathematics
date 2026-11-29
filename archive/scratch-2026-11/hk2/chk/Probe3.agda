{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module Probe3 where
open import Sovereign.Base.Trit using (Trit)

-- 最简: 隐式 A, 一个参数
p1 : ∀ {A} → (A → A) → A → A
p1 f x = f x

-- 隐式 X Y Z, 三个参数
p2 : ∀ {X Y Z} → (X → Y → Z → Trit) → Y → Z → X → Trit
p2 T y z x = T x y z

-- 显式集合参数
p3 : (X Y Z : Set) → (X → Y → Z → Trit) → Y → Z → X → Trit
p3 X Y Z T y z x = T x y z
