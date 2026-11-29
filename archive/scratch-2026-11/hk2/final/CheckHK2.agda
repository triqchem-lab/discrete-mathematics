{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckHK2 —— M23 / M24 / M24-a 的独立检查件: 主签名逐字重述(与源文件的顶层类型比对), exit=0 即通过。
--   另加几条「读法」检查: 定理对一切 r < 7 给出排除; 定理作用在 Strassen 的真实分解上;
--   见证记录的字段类型; 计数下界在零张量上的实例。
module CheckHK2 where

open import Data.Nat using (ℕ; zero; suc; pred; _^_; _≤_; _<_; s≤s)
open import Data.Nat.Properties using (<⇒≱; ≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; Σ; proj₁)
open import Data.Sum using (_⊎_; inj₁)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; _≢_)
open import Relation.Nullary using (¬_)
open import Data.Unit.Base using (⊤)
open import Relation.Nullary.Decidable.Core using (True)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.Matrix2 using (Mat2; mkMat2)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃; rank-strassen)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankHK2GF3
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (trit-comring; module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)

--------------------------------------------------------------------------------
-- §1 主定理（M24）
--------------------------------------------------------------------------------

-- ★★ GF(3) 上 ⟨2,2,2⟩ 的每个秩分解至少有 7 项
chk-lower : ∀ r → RankLE₃ 2 r → 7 ≤ r
chk-lower = rank-2x2-lower

-- 读法: 对每个 r < 7 都没有 r 项分解（特别是 6）
chk-no-below : ∀ r → r < 7 → ¬ RankLE₃ 2 r
chk-no-below r lt ρ = <⇒≱ lt (rank-2x2-lower r ρ)

chk-no-6 : ¬ RankLE₃ 2 6
chk-no-6 = chk-no-below 6 (s≤s ≤-refl)

-- 读法: 定理作用在库内真实的 7 项分解上, 不是空转
chk-strassen : 7 ≤ 7
chk-strassen = rank-2x2-lower 7 rank-strassen

-- 与 M13 合读
chk-exact : (∀ r → RankLE₃ 2 r → 7 ≤ r) × (RankLE₃ 2 7)
chk-exact = rank₂₂₂-is-7

-- K 上的下界与残差的切片下界
chk-K-bound : ∀ r → RankLE (Fin 2) (Fin 4) (Fin 4) TK r → 6 ≤ r
chk-K-bound = K-bound

chk-res-flatten : ∀ r (u v : Fin 4 → Trit) → RankLE (Fin 2) (Fin 4) (Fin 4) (Res u v) r → 4 ≤ r
chk-res-flatten = res-flatten

-- 超平面分类
chk-hyper-wit : (l0 l1 l2 l3 : Trit) → NZ l0 l1 l2 l3 → Σ Wit (λ w → Good w l0 l1 l2 l3)
chk-hyper-wit = hyper-wit

chk-wit-x00 : Σ Wit (λ w → Good w T₁ T₀ T₀ T₀)
chk-wit-x00 = hyper-wit T₁ T₀ T₀ T₀ (inj₁ (λ ()))

chk-wit-trace : Σ Wit (λ w → Good w T₁ T₀ T₀ T₁)
chk-wit-trace = hyper-wit T₁ T₀ T₀ T₁ (inj₁ (λ ()))

-- 见证记录的字段类型
chk-ker : ∀ (w : Wit) (l0 l1 l2 l3 : Trit) → Good w l0 l1 l2 l3 →
          ∀ j → sumFin (λ p → (Wit.row w j p) ⊗ (l4 l0 l1 l2 l3 p)) ≡ T₀
chk-ker w l0 l1 l2 l3 g = Good.ker g

chk-move : ∀ (w : Wit) (l0 l1 l2 l3 : Trit) → Good w l0 l1 l2 l3 → ∀ j y z →
           sumFin (λ p → (Wit.row w j p) ⊗ (T4 p y z)) ≡
           sumFin (λ k' → (Wit.matB w k' z) ⊗ sumFin (λ k → (Wit.matA w k y) ⊗ (TK j k k')))
chk-move w l0 l1 l2 l3 g = Good.move g

-- 读法: ℓ = x₀₀ 的见证是 (P, Q) = (I, diag(1, −1)), W₀ = J·Q = [[0,−1],[-1,0]]
--   —— 这四个闭值是内核从表里算出来的（W₀ ⊆ ker x₀₀ ✓）
chk-row-J₀ : Wit.row (proj₁ chk-wit-x00) fzero ix₀ ≡ T₀
chk-row-J₀ = refl
chk-row-J₁ : Wit.row (proj₁ chk-wit-x00) fzero ix₁ ≡ T₂
chk-row-J₁ = refl
chk-row-J₂ : Wit.row (proj₁ chk-wit-x00) fzero ix₂ ≡ T₂
chk-row-J₂ = refl
chk-row-J₃ : Wit.row (proj₁ chk-wit-x00) fzero ix₃ ≡ T₀
chk-row-J₃ = refl

-- 智能构造的类型: 判定为真时才给得出见证
chk-mkW : (P Q : Mat2 Trit) (l0 l1 l2 l3 : Trit) → True (good? (witOf P Q) l0 l1 l2 l3) →
          Σ Wit (λ w → Good w l0 l1 l2 l3)
chk-mkW = mkW

--------------------------------------------------------------------------------
-- §2 通用件（M23）
--------------------------------------------------------------------------------

chk-drop : ∀ {X Y Z r} (T : X → Y → Z → Trit) (ρ : RankLE X Y Z T (suc r)) (i : Fin (suc r)) →
  (∀ x → RankLE.ra ρ i x ≡ T₀) → RankLE X Y Z T r
chk-drop = rank-drop

chk-drop₃ : ∀ {X Y Z r} (T : X → Y → Z → Trit) (ρ : RankLE X Y Z T (suc r)) (i : Fin (suc r)) →
  (∀ z → RankLE.rc ρ i z ≡ T₀) → RankLE X Y Z T r
chk-drop₃ = rank-drop₃

chk-normalize :
  ∀ {X Y Z r} (T : X → Y → Z → Trit) (c : Z) (f : X → Trit) (g : Y → Trit) →
  (∀ x y → T x y c ≡ (f x) ⊗ (g y)) →
  ∀ (x₀ : X) (y₀ : Y) → ((f x₀) ⊗ (g y₀)) ≢ T₀ →
  (ρ : RankLE X Y Z T r) →
  Σ (Z → Trit) (λ w → ((w c ≡ T₁) ×
    RankLE X Y Z (λ x y z → (T x y z) ⊕ negate ((f x) ⊗ ((g y) ⊗ (w z)))) (pred r)))
chk-normalize = slice-normalize

chk-change₂ : ∀ {X Z k m r} (TK : X → Fin m → Z → Trit) (A : Fin m → Fin k → Trit)
               (cA : Fin k → Fin m → Trit) →
  (∀ k' k₀ → sumFin (λ w → (cA w k₀) ⊗ (A k' w)) ≡ δc k' k₀) →
  ∀ (TW : X → Fin k → Z → Trit) →
  (∀ x w z → TW x w z ≡ sumFin (λ k → (A k w) ⊗ (TK x k z))) →
  RankLE X (Fin k) Z TW r → RankLE X (Fin m) Z TK r
chk-change₂ = rank-change₂

chk-change₃ : ∀ {X Y k m r} (TK : X → Y → Fin m → Trit) (B : Fin m → Fin k → Trit)
               (cB : Fin k → Fin m → Trit) →
  (∀ k' k₀ → sumFin (λ w → (cB w k₀) ⊗ (B k' w)) ≡ δc k' k₀) →
  ∀ (TW : X → Y → Fin k → Trit) →
  (∀ x y w → TW x y w ≡ sumFin (λ k → (B k w) ⊗ (TK x y k))) →
  RankLE X Y (Fin k) TW r → RankLE X Y (Fin m) TK r
chk-change₃ = rank-change₃

chk-cong : ∀ {X Y Z r} {T T' : X → Y → Z → Trit} →
  (∀ x y z → T x y z ≡ T' x y z) → RankLE X Y Z T r → RankLE X Y Z T' r
chk-cong = rank-cong

-- 零张量的零项分解: 用来实例化计数下界
ρ₀ : RankLE (Fin 2) (Fin 2) (Fin 2) (λ _ _ _ → T₀) zero
ρ₀ = record { ra = λ () ; rb = λ () ; rc = λ () ; rank-eq = λ x y z → refl }

module S0 = SpanGen (Fin 2) (Fin 2) (Fin 2) (λ _ _ _ → T₀) zero ρ₀ 2 2 (λ j → j) (λ k → k)

chk-bound : ∀ d (emb : Fin (3 ^ d) → (Fin 2 → Fin 2 → Trit)) →
  (∀ κ κ' → (∀ x → S0.W (emb κ) x ≡ S0.W (emb κ') x) → κ ≡ κ') → d ≤ zero
chk-bound = S0.bound

-- 读法: 零张量上只能嵌入 Fin (3^0) —— 这是「下界不是空转」的下限一侧
emb₀ : Fin (3 ^ zero) → Fin 2 → Fin 2 → Trit
emb₀ κ x z = T₀

inj₀ : ∀ κ κ' → (∀ x → S0.W (emb₀ κ) x ≡ S0.W (emb₀ κ') x) → κ ≡ κ'
inj₀ fzero fzero h = refl

chk-bound₀ : zero ≤ zero
chk-bound₀ = S0.bound zero emb₀ inj₀

chk-span-full : ∀ (q : Fin 2 → Fin 2 → Trit) x →
  sumFin (λ i → (S0.coord q i) ⊗ (RankLE.ra ρ₀ i x)) ≡ S0.W q x
chk-span-full q x = S0.span-full q x

--------------------------------------------------------------------------------
-- §3 Trit 的交换环（M24-a）
--------------------------------------------------------------------------------

-- 冒烟测试（源文件里已有; 这里再独立写一条: 取反对乘法的分配）
chk-ring : ∀ a b → negate (a ⊗ b) ≡ (negate a) ⊗ b
chk-ring a b = TritSolver.solve 2 (λ x y → :- (x :* y) := (:- x) :* y) refl a b
