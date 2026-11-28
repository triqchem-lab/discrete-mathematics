{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3
-- M33（5b ④）: 3×3 矩阵的秩 —— 「计算 + 证据」的记录 RankF（2026-11-28 登记）。
--
-- 数学背景
--   把秩理解为「能把 A 写成秩一矩阵之和的最少片数」。本件不另立一个数值定义再证引理, 而是写成一个记录:
--     rk     : 秩的数值（0 / 1 / 2 / 3）
--     upper  : SumOf rk A                    —— 能用 rk 片拼成
--     lower  : ∀ k → SumOf k A → rk ≤ k      —— 用更少的片拼不成
--   rankF A 按三步搜索:
--     ① det₃ A ≠ 0 ⟹ rk = 3, 用列分解 A = Σₖ colₖ(A) ⊗ eₖ;
--     ② 否则找一个非零元 (r, c): 找不到 ⟹ A = 0, rk = 0;
--     ③ 以 (r, c) 为主元看 9 个交叉子式 xminor A r c p q: 全为零 ⟹ rk = 1（factor₁）; 否则 rk = 2（factor₂₃）。
--   下界一侧用的都是已入库的定理: 至多两片 ⟹ det = 0（det-sumOf≤2）; 至多一片 ⟹ 全部二阶子式为零
--   （minor-sumOf≤1）, 而交叉子式就是二阶子式（xminor-minor）。
--   「行列式–子式层级 = RREF 秩」在全枚举上验证过（engineering/oracle_matrix_rank3_gf3.py 甲, 19683 个矩阵）; 本件不涉及 RREF。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · ≮→≥（¬(k < n) ⟹ n ≤ k）、≤0→≡0、nz?（「非零」的可判定形式）、≢-no;
--   · find₁ / find₂（找第一个非零的项; Dec 与 ⊎ 当参数传给辅助函数, 不用 with）;
--   · col-decomp₃（列分解: 任何 3×3 矩阵都是三片）;
--   · 记录 RankF 与 ★★ rankF : ∀ A → RankF A。
--
-- 诚实边界
--   · 不改进任何下界。「Σ 秩 ≤ 片数」的聚合、Laderman 分解的 Δ = 4 属于 5c。
--   · 这里的「秩」就是「最少片数」。没有证「秩 = 行空间维数」「秩在行变换下不变」这类等价刻画。
--   · 搜索找到的主元是按行优先顺序的第一个非零元（find₁ 按 0、1、2 找）; 各条定理对任何非零主元都成立, 不依赖这一点。
--
-- 复用（先查后写）: det-sumOf≤2 / minor-sumOf≤1 / sumOf-0（Matrix3SumOfGF3）; xminor / xminor-minor（Matrix3CrossGF3）;
--   factor₁（Matrix3Factor2GF3）; factor₂₃（Matrix3Factor23GF3）; sumFin-δ（GF3Dim）; sumFin-cong（GF3LaplacianN）;
--   <⇒≤pred（Data.Nat.Properties）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 where

open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒≤pred)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_; ¬?)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-comm)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (_≟ₜ_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; minor₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3CrossGF3 using (xminor; xminor-minor)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3 using (factor₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor23GF3 using (factor₂₃)

open SumOf using (isSum)

--------------------------------------------------------------------------------
-- §1 序与「非零」的小引理
--------------------------------------------------------------------------------

-- ¬(k < n) ⟹ n ≤ k
≮→≥ : ∀ {k n : ℕ} → ¬ (k < n) → n ≤ k
≮→≥ {k} {zero} _ = z≤n
≮→≥ {zero} {suc n} h = ⊥-elim (h (s≤s z≤n))
≮→≥ {suc k} {suc n} h = s≤s (≮→≥ (λ lt → h (s≤s lt)))

-- m ≤ 0 ⟹ m ≡ 0
≤0→≡0 : ∀ {m : ℕ} → m ≤ zero → m ≡ zero
≤0→≡0 z≤n = refl

-- 「非零」的可判定形式
nz? : (x : Trit) → Dec (x ≢ T₀)
nz? x = ¬? (x ≟ₜ T₀)

-- 「不是非零」⟹ 零
≢-no : ∀ (x : Trit) → ¬ (x ≢ T₀) → x ≡ T₀
≢-no T₀ _ = refl
≢-no T₁ n = ⊥-elim (n (λ ()))
≢-no T₂ n = ⊥-elim (n (λ ()))

--------------------------------------------------------------------------------
-- §2 搜索: 找第一个非零的项
--------------------------------------------------------------------------------

-- 三个数里找非零的
find₁ : (f : Fin 3 → Trit) → (Σ (Fin 3) (λ i → f i ≢ T₀)) ⊎ (∀ i → f i ≡ T₀)
find₁ f = go (nz? (f fzero)) (nz? (f (fsuc fzero))) (nz? (f (fsuc (fsuc fzero))))
  where
  go : Dec (f fzero ≢ T₀) → Dec (f (fsuc fzero) ≢ T₀) → Dec (f (fsuc (fsuc fzero)) ≢ T₀) →
       (Σ (Fin 3) (λ i → f i ≢ T₀)) ⊎ (∀ i → f i ≡ T₀)
  go (yes p) _ _ = inj₁ (fzero , p)
  go (no _) (yes p) _ = inj₁ ((fsuc fzero) , p)
  go (no _) (no _) (yes p) = inj₁ ((fsuc (fsuc fzero)) , p)
  go (no n₀) (no n₁) (no n₂) = inj₂ z
    where
    z : ∀ i → f i ≡ T₀
    z fzero = ≢-no (f fzero) n₀
    z (fsuc fzero) = ≢-no (f (fsuc fzero)) n₁
    z (fsuc (fsuc fzero)) = ≢-no (f (fsuc (fsuc fzero))) n₂

-- 9 个数里找非零的（按行）
find₂ : (g : Fin 3 → Fin 3 → Trit) → (Σ (Fin 3 × Fin 3) (λ (i , j) → g i j ≢ T₀)) ⊎ (∀ i j → g i j ≡ T₀)
find₂ g = go (find₁ (g fzero)) (find₁ (g (fsuc fzero))) (find₁ (g (fsuc (fsuc fzero))))
  where
  go : (Σ (Fin 3) (λ j → g fzero j ≢ T₀)) ⊎ (∀ j → g fzero j ≡ T₀) →
       (Σ (Fin 3) (λ j → g (fsuc fzero) j ≢ T₀)) ⊎ (∀ j → g (fsuc fzero) j ≡ T₀) →
       (Σ (Fin 3) (λ j → g (fsuc (fsuc fzero)) j ≢ T₀)) ⊎ (∀ j → g (fsuc (fsuc fzero)) j ≡ T₀) →
       (Σ (Fin 3 × Fin 3) (λ (i , j) → g i j ≢ T₀)) ⊎ (∀ i j → g i j ≡ T₀)
  go (inj₁ (j , p)) _ _ = inj₁ ((fzero , j) , p)
  go (inj₂ _) (inj₁ (j , p)) _ = inj₁ (((fsuc fzero) , j) , p)
  go (inj₂ _) (inj₂ _) (inj₁ (j , p)) = inj₁ (((fsuc (fsuc fzero)) , j) , p)
  go (inj₂ z₀) (inj₂ z₁) (inj₂ z₂) = inj₂ all0
    where
    all0 : ∀ i j → g i j ≡ T₀
    all0 fzero j = z₀ j
    all0 (fsuc fzero) j = z₁ j
    all0 (fsuc (fsuc fzero)) j = z₂ j

--------------------------------------------------------------------------------
-- §3 列分解: 任何 3×3 矩阵都是三片
--------------------------------------------------------------------------------

-- 右因子取 λ k j → δc j k（δ 的两个指标这样放, 正好是 sumFin-δ 的形状）
col-sum₃ : ∀ (A : Mat₃) i j → A i j ≡ sumFin (λ k → ((A i k) ⊗ (δc j k)))
col-sum₃ A i j =
  sym (trans (sumFin-cong (λ k → ⊗-comm (A i k) (δc j k))) (sumFin-δ (λ k → A i k) j))

col-decomp₃ : ∀ (A : Mat₃) → SumOf 3 A
col-decomp₃ A = record { ℓ = ℓc ; rv = rvc ; isSum = col-sum₃ A }
  where
  ℓc : Fin 3 → Fin 3 → Trit
  ℓc k i = A i k

  rvc : Fin 3 → Fin 3 → Trit
  rvc k j = δc j k

--------------------------------------------------------------------------------
-- §4 记录 RankF: 秩 = 能拼成的最少片数（计算 + 证据）
--------------------------------------------------------------------------------

record RankF (A : Mat₃) : Set where
  field
    rk    : ℕ
    upper : SumOf rk A
    lower : ∀ k → SumOf k A → rk ≤ k

open RankF using (rk; upper; lower) public

-- det A ≠ 0: 少于三片拼不成
lower3 : ∀ (A : Mat₃) → det₃ A ≢ T₀ → ∀ k → SumOf k A → 3 ≤ k
lower3 A d k s = ≮→≥ (λ lt → d (det-sumOf≤2 (<⇒≤pred lt) s))

-- 主元非零: 零片拼不成
lower1 : ∀ (A : Mat₃) (r c : Fin 3) → A r c ≢ T₀ → ∀ k → SumOf k A → 1 ≤ k
lower1 A r c a≢0 k s = ≮→≥ (λ lt → a≢0 (isSum (subst (λ n → SumOf n A) (≤0→≡0 (<⇒≤pred lt)) s) r c))

-- 有非零的交叉子式: 至多一片拼不成
lower2 : ∀ (A : Mat₃) (r c p q : Fin 3) → xminor A r c p q ≢ T₀ → ∀ k → SumOf k A → 2 ≤ k
lower2 A r c p q m≢0 k s =
  ≮→≥ (λ lt → m≢0 (trans (xminor-minor A r c p q) (minor-sumOf≤1 (<⇒≤pred lt) s r p c q)))

lower0 : ∀ (A : Mat₃) k → SumOf k A → 0 ≤ k
lower0 A k s = z≤n

-- ★★ 每个矩阵都有秩: 三步搜索
rankF : ∀ (A : Mat₃) → RankF A
rankF A = go-det (nz? (det₃ A))
  where
  go-det : Dec (det₃ A ≢ T₀) → RankF A
  go-det (yes d) = record { rk = 3 ; upper = col-decomp₃ A ; lower = lower3 A d }
  go-det (no n) = go-nz (find₂ A)
    where
    det₀ : det₃ A ≡ T₀
    det₀ = ≢-no (det₃ A) n

    go-nz : (Σ (Fin 3 × Fin 3) (λ (i , j) → A i j ≢ T₀)) ⊎ (∀ i j → A i j ≡ T₀) → RankF A
    go-nz (inj₂ h) = record { rk = zero ; upper = sumOf-0 h ; lower = lower0 A }
    go-nz (inj₁ ((r , c) , a≢0)) = go-x (find₂ (λ p q → xminor A r c p q))
      where
      go-x : (Σ (Fin 3 × Fin 3) (λ (p , q) → xminor A r c p q ≢ T₀)) ⊎ (∀ p q → xminor A r c p q ≡ T₀) → RankF A
      go-x (inj₂ hz) = record { rk = 1 ; upper = factor₁ A r c a≢0 hz ; lower = lower1 A r c a≢0 }
      go-x (inj₁ ((p , q) , m≢0)) =
        record { rk = 2 ; upper = factor₂₃ A r c a≢0 det₀ ; lower = lower2 A r c p q m≢0 }
