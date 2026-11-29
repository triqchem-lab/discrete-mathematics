{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckM22 —— M22 独立检查件: 主签名逐字重述(与 TensorRankIndexGF3.agda 的顶层类型比对), exit=0 即通过。
-- 另加几条「读法」检查: 记录字段的类型; 由引理串起来的具体命题; 陈述层的展开。
module CheckM22 where

open import Data.Nat using (ℕ; _≤_)
open import Data.Fin using (Fin) renaming (zero to fzero)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3

--------------------------------------------------------------------------------
-- §1 泛型谓词的四个字段(类型逐字重述)
--------------------------------------------------------------------------------

chk-ra : ∀ X Y Z (T : X → Y → Z → Trit) r → RankLE X Y Z T r → Fin r → X → Trit
chk-ra X Y Z T r ρ = RankLE.ra ρ

chk-rb : ∀ X Y Z (T : X → Y → Z → Trit) r → RankLE X Y Z T r → Fin r → Y → Trit
chk-rb X Y Z T r ρ = RankLE.rb ρ

chk-rc : ∀ X Y Z (T : X → Y → Z → Trit) r → RankLE X Y Z T r → Fin r → Z → Trit
chk-rc X Y Z T r ρ = RankLE.rc ρ

chk-eq : ∀ X Y Z (T : X → Y → Z → Trit) r (ρ : RankLE X Y Z T r) x y z →
  sumFin (λ i → (RankLE.ra ρ i x) ⊗ ((RankLE.rb ρ i y) ⊗ (RankLE.rc ρ i z))) ≡ T x y z
chk-eq X Y Z T r ρ x y z = RankLE.rank-eq ρ x y z

-- 往返
chk→ : ∀ n r → RankLE₃ n r → RankLE (Pos n) (Pos n) (Out n) (mm n) r
chk→ = rankLE₃→idx

chk← : ∀ n r → RankLE (Pos n) (Pos n) (Out n) (mm n) r → RankLE₃ n r
chk← = idx→rankLE₃

--------------------------------------------------------------------------------
-- §2 拉回 / 不变性
--------------------------------------------------------------------------------

chk-pull : (X' : Set) → ∀ {X Y Z r} (T : X → Y → Z → Trit) (g : X' → X) →
  RankLE X Y Z T r → RankLE X' Y Z (λ x' y z → T (g x') y z) r
chk-pull = rank-pull

chk-invar : (X' : Set) → ∀ {X Y Z r} (T : X → Y → Z → Trit) (g : X' → X) (h : X → X') →
  (∀ x → g (h x) ≡ x) → RankLE X' Y Z (λ x' y z → T (g x') y z) r → RankLE X Y Z T r
chk-invar = rank-invar

--------------------------------------------------------------------------------
-- §3 线性限制
--------------------------------------------------------------------------------

chk-restrict-eq : ∀ {k m r} {Y Z : Set} (T : Fin m → Y → Z → Trit) (ρ : RankLE (Fin m) Y Z T r) →
  (s : Fin k → Fin m → Trit) (j : Fin k) (y : Y) (z : Z) →
  sumFin (λ i → (sumFin (λ x → (s j x) ⊗ (RankLE.ra ρ i x))) ⊗
                ((RankLE.rb ρ i y) ⊗ (RankLE.rc ρ i z))) ≡
  sumFin (λ x → (s j x) ⊗ (T x y z))
chk-restrict-eq = restrict-eq

chk-restrict : ∀ {k m r} {Y Z : Set} (T : Fin m → Y → Z → Trit) (s : Fin k → Fin m → Trit) →
  RankLE (Fin m) Y Z T r → RankLE (Fin k) Y Z (λ j y z → sumFin (λ x → (s j x) ⊗ (T x y z))) r
chk-restrict = rank-restrict

--------------------------------------------------------------------------------
-- §4 对称
--------------------------------------------------------------------------------

chk-swap₁₂ : ∀ a b c → (b ⊗ (a ⊗ c)) ≡ (a ⊗ (b ⊗ c))
chk-swap₁₂ = ⊗-swap₁₂

chk-swap : ∀ {X Y Z r} (T : X → Y → Z → Trit) →
  RankLE X Y Z T r → RankLE Y X Z (λ y x z → T x y z) r
chk-swap = rank-swap

chk-rot : ∀ {X Y Z r} (T : X → Y → Z → Trit) →
  RankLE X Y Z T r → RankLE Y Z X (λ y z x → T x y z) r
chk-rot = rank-rot

--------------------------------------------------------------------------------
-- §5 陈述层
--------------------------------------------------------------------------------

chk-boundary : Set
chk-boundary = bläser₃-boundary

-- 展开式(与 ω₃-boundary 同一种写法: 一个 Set)
chk-boundary-unfold : bläser₃-boundary ≡ (∀ r → RankLE₃ 3 r → 19 ≤ r)
chk-boundary-unfold = refl

chk-flatten : bläser₃-boundary → ∀ r → RankLE₃ 3 r → 9 ≤ r
chk-flatten = bläser₃→flatten

chk-compatible : bläser₃-boundary → 19 ≤ 23
chk-compatible = sentinel-compatible

--------------------------------------------------------------------------------
-- 读法检查: 由引理串起来的具体命题
--------------------------------------------------------------------------------

-- (1) 对换两次 = 没动
chk-swap² : ∀ {X Y Z r} (T : X → Y → Z → Trit) → RankLE X Y Z T r → RankLE X Y Z T r
chk-swap² T ρ = rank-swap (λ y x z → T x y z) (rank-swap T ρ)

-- (2) Laderman 的 23 项分解: 先拉回到 Fin 3(只取第一行), 再线性限制到任意 2 维子空间, 仍是 23 项
chk-chain : (s : Fin 2 → Fin 3 → Trit) →
  RankLE (Fin 2) (Pos 3) (Out 3)
         (λ j y z → sumFin (λ x → (s j x) ⊗ (mm 3 (x , fzero) y z))) 23
chk-chain s =
  rank-restrict (λ x y z → mm 3 (x , fzero) y z) s
    (rank-pull (Fin 3) (mm 3) (λ x → x , fzero) (rankLE₃→idx 3 23 rank-laderman))

-- (3) 循环三次 = 没动
chk-rot³ : ∀ {X Y Z r} (T : X → Y → Z → Trit) → RankLE X Y Z T r → RankLE X Y Z T r
chk-rot³ T ρ =
  rank-rot (λ z x y → T x y z) (rank-rot (λ y z x → T x y z) (rank-rot T ρ))
