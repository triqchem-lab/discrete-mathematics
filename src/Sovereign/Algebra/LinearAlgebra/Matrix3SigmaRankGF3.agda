{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3SigmaRankGF3
-- M34（5c）: 聚合 —— 首因子由 N 个秩一片块拼成 ⟹ Σₜ rk (a t) ≤ N（2026-11-28 登记）。
--
-- 数学背景
--   M27（秩预算）证的是「首因子由 N 个片拼成 ⟹ n³ ≤ N」, 结论是对片数说的。本件把片数换成秩的和:
--       Σₜ rk (a t) ≤ N        （每个首因子的秩之和不超过片数）。
--   证明对片数 N 归纳。N = suc N′ 时取第一片（属于第 t₀ 项), 其余 N′ 片拼出 a′; 只有第 t₀ 项变了:
--   a t₀ = a′ t₀ ⊕ (秩一片)。由 RankF 的 upper / lower 得「加一片, 秩至多加一」（rk-sub; 不需要行列式）,
--   其余项点态相等、秩不变（rk-cong）。于是
--       Σ rk (a t) ≤ Σ (rk (a′ t) + [t = t₀]) = Σ rk (a′ t) + 1 ≤ N′ + 1。
--   关于和的三条引理: Σℕ-mono（逐项 ≤ ⟹ 和 ≤）、Σℕ-cong、Σℕ-point（只给一项加 1, 和恰加 1）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · Σℕ（Fin r 上取 ℕ 值的和）与 Σℕ-cong / Σℕ-zero / Σℕ-mono / Σℕ-point; δN 与 δN-eq / δN-neq;
--   · rk-cong（点态相等的矩阵秩相同）、rk-sub（rk (X ⊕ u ⊗ v) ≤ rk X + 1）;
--   · ★★ Σ-rank : Pieces 3 N r a → Σℕ (λ t → rk (rankF (matP a t))) ≤ N;
--   · ★★ laderman-Σrk : Laderman 的 23 个首因子的秩之和 = 31（内核计算）;
--   · ★ laderman-31 : Pieces 3 30 23 (ra ρL) → ⊥ —— M28 的 31 片少一片就拼不出来。
--
-- 诚实边界
--   · 这还不是「对真实分解 Σ 秩 ≥ n³」: 那要把每一项的 SumOf 拼回一个 Pieces 才能接上 M27 的 rank-budget
--     （5c 余下的一步; 库内有 sumFin-↑ 可用）。本件只给出不等式的一半。
--   · 不改进任何下界。
--
-- 复用（先查后写）: Pieces（TensorRankBudgetGF3, M27）; oneIf / oneIf-no（TensorRankGF3 / TensorRankPowGF3）;
--   sumOf-0 / sumOf-suc / sumOf-cong（Matrix3SumOfGF3）; RankF / rankF / ≤0→≡0（Matrix3RankGF3, M33）;
--   dec⊎（Matrix3Factor23GF3, M32）; +-mono-≤ / +-monoˡ-≤ / +-assoc / +-comm / +-identityʳ（Data.Nat.Properties）。
--
-- 工程注记: 「指标是不是 t₀」的数值 δN 直接按结构递归定义（δN (fsuc t) (fsuc t₀) = δN t t₀ 是定义等价）,
--   不写成「t ≟ t₀ 再转成数」——那样 δN (fsuc t) (fsuc t₀) 与 δN t t₀ 不是定义等价。情形分解不用 with。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3SigmaRankGF3 where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-identityʳ; +-mono-≤; +-monoˡ-≤; +-assoc; +-comm; ≤-refl; ≤-reflexive; ≤-trans; ≤-antisym; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product using (_,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec)

open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; ⊕-comm; ⊕-identityʳ; ⊗-assoc; ⊗-zeroˡ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; oneIf)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (oneIf-no)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBudgetGF3 using (Pieces)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor23GF3 using (dec⊎)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (raL)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (ρL; pieces-laderman)

open Pieces using (own; assemble) renaming (ℓ to ℓP; rv to rvP)
open RankLE using (ra)

--------------------------------------------------------------------------------
-- §1 Fin r 上取 ℕ 值的和
--------------------------------------------------------------------------------

Σℕ : ∀ {r} → (Fin r → ℕ) → ℕ
Σℕ {zero} f = zero
Σℕ {suc r} f = (f fzero) + (Σℕ (λ t → f (fsuc t)))

Σℕ-cong : ∀ {r} {g h : Fin r → ℕ} → (∀ t → g t ≡ h t) → Σℕ g ≡ Σℕ h
Σℕ-cong {zero} e = refl
Σℕ-cong {suc r} e = cong₂ _+_ (e fzero) (Σℕ-cong (λ t → e (fsuc t)))

Σℕ-zero : ∀ {r} → Σℕ {r} (λ _ → zero) ≡ zero
Σℕ-zero {zero} = refl
Σℕ-zero {suc r} = Σℕ-zero {r}

-- 逐项 ≤ ⟹ 和 ≤
Σℕ-mono : ∀ {r} (g h : Fin r → ℕ) → (∀ t → g t ≤ h t) → Σℕ g ≤ Σℕ h
Σℕ-mono {zero} g h le = z≤n
Σℕ-mono {suc r} g h le =
  +-mono-≤ (le fzero) (Σℕ-mono (λ t → g (fsuc t)) (λ t → h (fsuc t)) (λ t → le (fsuc t)))

-- 「t 是不是 t₀」的数值: 是 1, 不是 0（按结构递归）
δN : ∀ {r} (t t₀ : Fin r) → ℕ
δN fzero fzero = 1
δN fzero (fsuc t₀) = 0
δN (fsuc t) fzero = 0
δN (fsuc t) (fsuc t₀) = δN t t₀

δN-eq : ∀ {r} (t : Fin r) → δN t t ≡ 1
δN-eq fzero = refl
δN-eq (fsuc t) = δN-eq t

δN-neq : ∀ {r} (t t₀ : Fin r) → t ≢ t₀ → δN t t₀ ≡ 0
δN-neq fzero fzero e = ⊥-elim (e refl)
δN-neq fzero (fsuc t₀) e = refl
δN-neq (fsuc t) fzero e = refl
δN-neq (fsuc t) (fsuc t₀) e = δN-neq t t₀ (λ h → e (cong fsuc h))

-- 只给一项加 1, 和恰加 1
Σℕ-point : ∀ {r} (f : Fin r → ℕ) (t₀ : Fin r) → Σℕ (λ t → (f t) + (δN t t₀)) ≡ (Σℕ f) + 1
Σℕ-point {suc r} f fzero =
  trans (cong (λ x → ((f fzero) + 1) + x) (Σℕ-cong (λ t → +-identityʳ (f (fsuc t)))))
        (trans (+-assoc (f fzero) 1 (Σℕ (λ t → f (fsuc t))))
               (trans (cong (λ x → (f fzero) + x) (+-comm 1 (Σℕ (λ t → f (fsuc t)))))
                      (sym (+-assoc (f fzero) (Σℕ (λ t → f (fsuc t))) 1))))
Σℕ-point {suc r} f (fsuc t₀) =
  trans (cong (λ x → x + (Σℕ (λ t → (f (fsuc t)) + (δN (fsuc t) (fsuc t₀))))) (+-identityʳ (f fzero)))
        (trans (cong (λ x → (f fzero) + x) (Σℕ-point (λ t → f (fsuc t)) t₀))
               (sym (+-assoc (f fzero) (Σℕ (λ t → f (fsuc t))) 1)))

--------------------------------------------------------------------------------
-- §2 秩的两条读法
--------------------------------------------------------------------------------

-- 点态相等的矩阵秩相同
rk-cong : ∀ {X Y : Mat₃} → (∀ i j → (X i j) ≡ (Y i j)) → rk (rankF X) ≡ rk (rankF Y)
rk-cong {X} {Y} h =
  ≤-antisym (lower (rankF X) (rk (rankF Y)) (sumOf-cong (λ i j → sym (h i j)) (upper (rankF Y))))
            (lower (rankF Y) (rk (rankF X)) (sumOf-cong h (upper (rankF X))))

-- 加一片, 秩至多加一
rk-sub : ∀ (X : Mat₃) (u v : Fin 3 → Trit) →
         rk (rankF (λ i j → (X i j) ⊕ ((u i) ⊗ (v j)))) ≤ (rk (rankF X)) + 1
rk-sub X u v =
  ≤-trans (lower (rankF (λ i j → (X i j) ⊕ ((u i) ⊗ (v j)))) (suc (rk (rankF X)))
                  (sumOf-suc u v (upper (rankF X))))
          (≤-reflexive (sym (+-comm (rk (rankF X)) 1)))

--------------------------------------------------------------------------------
-- §3 ★★ 聚合: 首因子由 N 个片拼成 ⟹ Σ 秩 ≤ N
--------------------------------------------------------------------------------

-- 首因子写成 Mat₃
matP : ∀ {r} (a : Fin r → Pos 3 → Trit) (t : Fin r) → Mat₃
matP a t i j = a t (i , j)

-- 去掉第一片之后剩下的首因子（Pos 3 → Trit 的形状, 以及写成 Mat₃ 的读法）
tailP : ∀ {r N} {a : Fin r → Pos 3 → Trit} (pc : Pieces 3 (suc N) r a) (t : Fin r) → Pos 3 → Trit
tailP pc t (i , j) = sumFin (λ u → (oneIf (own pc (fsuc u)) t) ⊗ ((ℓP pc (fsuc u) i) ⊗ (rvP pc (fsuc u) j)))

tailA : ∀ {r N} {a : Fin r → Pos 3 → Trit} (pc : Pieces 3 (suc N) r a) (t : Fin r) → Mat₃
tailA pc t i j = tailP pc t (i , j)

-- 剩下的片拼出剩下的首因子
pieces-tail : ∀ {r N} {a : Fin r → Pos 3 → Trit} (pc : Pieces 3 (suc N) r a) → Pieces 3 N r (tailP pc)
pieces-tail pc =
  record { ℓ = (λ u → ℓP pc (fsuc u)) ; rv = (λ u → rvP pc (fsuc u)) ; own = (λ u → own pc (fsuc u)) ; assemble = λ t i j → refl }

-- a t = (剩下的首因子) ⊕ (第一片; 左向量带上 oneIf t₀ t)
pieces-head-tail : ∀ {r N} {a : Fin r → Pos 3 → Trit} (pc : Pieces 3 (suc N) r a) (t : Fin r) (i j : Fin 3) →
            (matP a t i j) ≡ ((tailA pc t i j) ⊕ (((oneIf (own pc fzero) t) ⊗ (ℓP pc fzero i)) ⊗ (rvP pc fzero j)))
pieces-head-tail pc t i j =
  trans (assemble pc t i j)
        (trans (⊕-comm ((oneIf (own pc fzero) t) ⊗ ((ℓP pc fzero i) ⊗ (rvP pc fzero j))) (tailA pc t i j))
               (cong (λ e → (tailA pc t i j) ⊕ e)
                     (sym (⊗-assoc (oneIf (own pc fzero) t) (ℓP pc fzero i) (rvP pc fzero j)))))

-- 逐项: rk (a t) ≤ rk (剩下的首因子) + [t = t₀]
term-bound : ∀ {r N} (a : Fin r → Pos 3 → Trit) (pc : Pieces 3 (suc N) r a) (t : Fin r) →
             (rk (rankF (matP a t))) ≤ (rk (rankF (tailA pc t))) + (δN t (own pc fzero))
term-bound a pc t = go (dec⊎ (t ≟ own pc fzero))
  where
  go : (t ≡ own pc fzero) ⊎ (t ≢ own pc fzero) →
      (rk (rankF (matP a t))) ≤ (rk (rankF (tailA pc t))) + (δN t (own pc fzero))
  -- t = t₀: 第一片属于这一项, 秩至多加一
  go (inj₁ refl) =
    ≤-trans (≤-reflexive (rk-cong (pieces-head-tail pc t)))
            (≤-trans (rk-sub (tailA pc t) (λ i → (oneIf (own pc fzero) t) ⊗ (ℓP pc fzero i)) (rvP pc fzero))
                     (≤-reflexive (cong (λ n → (rk (rankF (tailA pc t))) + n) (sym (δN-eq t)))))
  -- t ≠ t₀: 第一片在这一项上是零, 矩阵没变
  go (inj₂ ne) =
    ≤-trans (≤-reflexive (rk-cong (λ i j → trans (pieces-head-tail pc t i j) (unchanged i j))))
            (≤-trans (≤-reflexive (sym (+-identityʳ (rk (rankF (tailA pc t))))))
                     (≤-reflexive (cong (λ n → (rk (rankF (tailA pc t))) + n) (sym (δN-neq t (own pc fzero) ne)))))
    where
    -- t ≠ t₀: 第一片在这一项上的系数是零
    one-zero : oneIf (own pc fzero) t ≡ T₀
    one-zero = oneIf-no (own pc fzero) t (λ e → ne (sym e))

    unchanged : ∀ i j →
      ((tailA pc t i j) ⊕ (((oneIf (own pc fzero) t) ⊗ (ℓP pc fzero i)) ⊗ (rvP pc fzero j))) ≡ (tailA pc t i j)
    unchanged i j =
      trans (cong (λ w → (tailA pc t i j) ⊕ ((w ⊗ (ℓP pc fzero i)) ⊗ (rvP pc fzero j))) one-zero)
            (trans (cong (λ e → (tailA pc t i j) ⊕ e)
                          (trans (cong (λ y → y ⊗ (rvP pc fzero j)) (⊗-zeroˡ (ℓP pc fzero i)))
                                 (⊗-zeroˡ (rvP pc fzero j))))
                   (⊕-identityʳ (tailA pc t i j)))

-- ★★ 聚合
Σ-rank : ∀ N {r} (a : Fin r → Pos 3 → Trit) (pc : Pieces 3 N r a) → Σℕ (λ t → rk (rankF (matP a t))) ≤ N
-- N = 0: 每个首因子都是零矩阵, 秩为 0
Σ-rank zero {r} a pc =
  ≤-reflexive (trans (Σℕ-cong (λ t → ≤0→≡0 (lower (rankF (matP a t)) zero (sumOf-0 (λ i j → assemble pc t i j)))))
                     (Σℕ-zero {r}))
-- N = suc N′: 去掉第一片, 对剩下的归纳
Σ-rank (suc N) a pc =
  ≤-trans (Σℕ-mono _ _ (λ t → term-bound a pc t))
          (≤-trans (≤-reflexive (Σℕ-point (λ t → rk (rankF (tailA pc t))) (own pc fzero)))
                   (≤-trans (+-monoˡ-≤ 1 (Σ-rank N (tailP pc) (pieces-tail pc)))
                             (≤-reflexive (+-comm N 1))))

--------------------------------------------------------------------------------
-- §4 Laderman 分解上的读法
--------------------------------------------------------------------------------

-- ★★ Laderman 的 23 个首因子: 秩之和 = 31（17 个 1、4 个 2、2 个 3; 内核计算）
laderman-Σrk : Σℕ (λ t → rk (rankF (matP (ra ρL) t))) ≡ 31
laderman-Σrk = refl

-- ★ M28 的 31 片少一片就拼不出来: 30 片给出 Σ 秩 ≤ 30, 与上一条矛盾
laderman-30→⊥ : Pieces 3 30 23 (ra ρL) → ⊥
laderman-30→⊥ pc = <⇒≱ {x = 30} {y = 31} (s≤s ≤-refl) (≤-trans (≤-reflexive (sym laderman-Σrk)) (Σ-rank 30 (ra ρL) pc))

-- 读法: M28 的片数与 Σ 秩是同一个数
laderman-pieces=Σrk : Σℕ (λ t → rk (rankF (matP (ra ρL) t))) ≤ 31
laderman-pieces=Σrk = Σ-rank 31 (ra ρL) pieces-laderman
