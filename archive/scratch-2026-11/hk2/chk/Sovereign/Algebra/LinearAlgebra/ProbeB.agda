{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
-- M45: Wang 框架证书里 degenerate 与 backtracking 两类叶子的通用形状, 外加展平叶的独立性证书格式（2026-11-29 登记）。
--
-- 数学背景
--   工程证书（736 个轨道）的条目按技术分 flatten 15 / forced 2 / degenerate 380 / backtracking 339。
--   每个轨道是矩阵空间 A = Mat₃ 的一个子空间 V（由约束行给出）, 界是 ⟨3,3,3⟩ 限制到 V × B × C 之后的张量秩的下界。
--   把限制后的张量写在 V 的一组基上: ix B k = SL (B k)（k 是基向量的编号）。这时分解的第一因子是向量 a ∈ Fᵈ。
--   · degenerate: 条目只说「V 的某个超平面 V′ 上的界不低于本条的界」。可靠性 = 限制单调:
--     T_V 限制到 V′ ⊆ V 之后, 每一项的限制仍是秩 1 的, 项数不增（M22 的 ★ rank-restrict 就是这一步）。
--   · backtracking: 反设有 L−1 项的分解。给每个非零首因子 a 贴「与它成比例的那条候选超平面泛函 ω」,
--     按候选下标非增的次序走证书里的树, 每走一格取一项; 叶子处对 mask 选中的那几格加约束（限制到对应超平面之交）。
--     每个被选中的项都与自己那条候选成比例, 所以被消掉（★ kill）; 剩下的项数 ≤ L−1−popcount(mask),
--     而查到的下界说至少还要 b 项, popcount(mask) + b ≥ L, 矛盾。
--     深度 1 的树（339 条里的 32 条, 包括最顶上的 17 ≥ 1 + 16、16 ≥ 1 + 15 …）就是 ★ bt₁: 取一个非零项, 消掉它。
--   · flatten: 三个循环位里某一个的展平秩 ≤ 项数。本件给的是「独立行数 ≤ 项数」（★ rows-bound / rows-bound-y）
--     和一种证书格式: 「每列上 3 行独立」拼成「9 行独立」（★ module FlattenRows）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 ix、TB-ix、rank-ix、rank-coef（基指标形式与系数形式（M38 的 TB）互相搬）;
--   · §2 kill、kill-drop（限制到超平面并丢掉一项）;
--   · §3 rows-bound、rows-bound-y（展平下界）;
--   · §4 bt₁（一级回溯的可靠性）;
--   · §5 ★ module FlattenRows（每列 3 行独立 ⟹ 沿 y 展平秩 9）。
--
-- 诚实边界
--   · 本件只有通用的引理, 不含任何具体轨道; 具体轨道在 M46（degenerate 轨道 19 / 22、一级回溯轨道 28 / 63）。
--   · 一般深度的回溯树（339 条里的 307 条）的可靠性引理不在本件。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: RankLE·rank-pull·rank-restrict·rank-swap(TensorRankIndexGF3, M22) /
--   rank-drop·rank-cong·sumFin-nonzero·sumFin-scale·sumFin-swap-lin(TensorRankAlgebraGF3, M23) /
--   sumFin-combine·sumFin-⊗ʳ(TensorRankPowGF3) / lin-dim·par·TB(Matrix3SubspaceGF3, M38) /
--   SL·SL-eval(Matrix3HyperplaneGF3, M36) / δc·sumFin-δ(GF3Dim) / δc-sym(TensorRankFlattenGF3) /
--   sumFin·sumFin-cong·sumFin-zero(GF3LaplacianN) / sumFin-add(GF3RankNullity) /
--   remQuot(Data.Fin) / remQuot-combine·combine-surjective(Data.Fin.Properties) / TritSolver(RingTheory/TritStdlibRing)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.ProbeB where

open import Data.Nat using (ℕ; zero; suc; _≤_; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin; combine; remQuot) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (remQuot-combine; combine-surjective)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊗-zeroˡ; ⊗-zeroʳ; ⊕-identityʳ; ⊗-comm)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (δc-sym)
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale; sumFin-neg; sumFin-swap-lin; sumFin-nonzero; rank-drop; rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-combine; sumFin-⊗ʳ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-pull; rank-restrict; rank-swap)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL; SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB; lin-dim)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open RankLE using (ra; rb; rc; rank-eq)

--------------------------------------------------------------------------------
-- §1 基指标形式与系数形式
--------------------------------------------------------------------------------

-- 限制到 V = span{B 0, …} 的张量, 写在基向量上
ix : ∀ {d} (B : Fin d → Mat₃) → Fin d → Pos 3 → Out 3 → Trit
ix B k y z = SL (B k) y z

-- 系数形式 = 基指标形式的线性组合
TB-ix : ∀ {d} (B : Fin d → Mat₃) (c : Fin d → Trit) y z → (TB B c y z) ≡ sumFin (λ k → (c k) ⊗ (ix B k y z))
TB-ix {d} B c (a , b) (k' , k) =
  sym (trans (sumFin-cong (λ m → trans (cong (λ q → (c m) ⊗ q) (SL-eval (B m) a b k' k))
                                      (TritSolver.solve 3 (λ cc mm dd → (cc :* (mm :* dd)) := ((cc :* mm) :* dd)) refl (c m) (B m k' a) (δc b k))))
          (trans (sumFin-⊗ʳ (λ m → (c m) ⊗ (B m k' a)) (δc b k))
                (sym (SL-eval (par B c) a b k' k))))

-- 系数形式 ⟹ 基指标形式（系数取基向量）
rank-ix : ∀ {d} {r} (B : Fin d → Mat₃) → RankLE (Fin d → Trit) (Pos 3) (Out 3) (TB B) r → RankLE (Fin d) (Pos 3) (Out 3) (ix B) r
rank-ix {d} {r} B ρ = rank-cong h (rank-pull (Fin d) (TB B) (λ k → δc k) ρ)
  where
  h : ∀ k y z → (TB B (δc k) y z) ≡ (ix B k y z)
  h k y z = trans (TB-ix B (δc k) y z) (sumFin-δ (λ k' → ix B k' y z) k)

-- 基指标形式 ⟹ 系数形式（线性延拓）
rank-coef : ∀ {d} {r} (B : Fin d → Mat₃) → RankLE (Fin d) (Pos 3) (Out 3) (ix B) r → RankLE (Fin d → Trit) (Pos 3) (Out 3) (TB B) r
rank-coef {d} {r} B ρ = record { ra = λ i c → sumFin (λ k → (c k) ⊗ (ra ρ i k)) ; rb = rb ρ ; rc = rc ρ ; rank-eq = prf }
  where
  prf : ∀ c y z → sumFin (λ i → (sumFin (λ k → (c k) ⊗ (ra ρ i k))) ⊗ ((rb ρ i y) ⊗ (rc ρ i z))) ≡ (TB B c y z)
  prf c y z =
    trans (sym (sumFin-swap-lin d r (λ k → c k) (λ i k → ra ρ i k) (λ i → (rb ρ i y) ⊗ (rc ρ i z))))
          (trans (sumFin-cong (λ k → cong (λ q → (c k) ⊗ q) (rank-eq ρ k y z))) (sym (TB-ix B c y z)))

--------------------------------------------------------------------------------
-- §2 限制到超平面, 消掉一项
--------------------------------------------------------------------------------

-- a 与 ω 成比例, A 的行都与 ω 正交 ⟹ a 限制到 A 的行空间上恒零
kill : ∀ {d e} (A : Fin e → Fin d → Trit) (ω : Fin d → Trit) → (∀ j → sumFin (λ k → (A j k) ⊗ (ω k)) ≡ T₀) →
  ∀ a μ → (∀ k → (a k) ≡ (μ ⊗ (ω k))) → ∀ j → sumFin (λ k → (A j k) ⊗ (a k)) ≡ T₀
kill {d} {e} A ω orth a μ prop j =
  trans (sumFin-cong (λ k → trans (cong (λ q → (A j k) ⊗ q) (prop k))
                                   (TritSolver.solve 3 (λ m aa w → (aa :* (m :* w)) := (m :* (aa :* w))) refl μ (A j k) (ω k))))
        (trans (sumFin-scale μ (λ k → (A j k) ⊗ (ω k)))
              (trans (cong (λ q → μ ⊗ q) (orth j)) (⊗-zeroʳ μ)))

-- 沿 A 限制之后第 i₀ 项恒零, 把它丢掉
kill-drop : ∀ {d e} {Y Z r} (T : Fin d → Y → Z → Trit) (A : Fin e → Fin d → Trit) (ρ : RankLE (Fin d) Y Z T (suc r)) (i₀ : Fin (suc r)) →
  (∀ j → sumFin (λ k → (A j k) ⊗ (ra ρ i₀ k)) ≡ T₀) →
  RankLE (Fin e) Y Z (λ j y z → sumFin (λ k → (A j k) ⊗ (T k y z))) r
kill-drop {d} {e} {Y} {Z} {r} T A ρ i₀ h = rank-drop _ (rank-restrict T A ρ) i₀ h

--------------------------------------------------------------------------------
-- §3 展平下界: 独立行数 ≤ 项数
--------------------------------------------------------------------------------

-- 沿第一变元切开, b 行线性无关 ⟹ 至少 b 项
rows-bound : ∀ {X Y Z r b} (T : X → Y → Z → Trit) (ρ : RankLE X Y Z T r) (rows : Fin b → X) →
  (∀ κ → (∀ y z → sumFin (λ j → (κ j) ⊗ (T (rows j) y z)) ≡ T₀) → ∀ j → (κ j) ≡ T₀) → b ≤ r
rows-bound {X} {Y} {Z} {r} {b} T ρ rows inj = lin-dim φ inj′
  where
  φ : (Fin b → Trit) → (Fin r → Trit)
  φ κ i = sumFin (λ j → (κ j) ⊗ (ra ρ i (rows j)))

  R : Fin r → Y → Z → Trit
  R i y z = (rb ρ i y) ⊗ (rc ρ i z)

  -- 两个线性组合之差在每一行上恒零
  diff-is-zero : ∀ κ κ' → (∀ i → (φ κ) i ≡ (φ κ') i) → ∀ y z →
    sumFin (λ j → ((κ j) ⊕ negate (κ' j)) ⊗ (T (rows j) y z)) ≡ T₀
  diff-is-zero κ κ' h y z =
    trans (sumFin-cong (λ j → cong (λ q → ((κ j) ⊕ negate (κ' j)) ⊗ q) (sym (rank-eq ρ (rows j) y z))))
          (trans (sumFin-swap-lin b r (λ j → (κ j) ⊕ negate (κ' j)) (λ i j → ra ρ i (rows j)) (λ i → R i y z))
                (trans (sumFin-cong (λ i → trans (cong (λ q → q ⊗ (R i y z)) (inner i))
                                          (trans (cong (λ q → q ⊗ (R i y z)) (h′ i)) (⊗-zeroˡ (R i y z)))))
                      sumFin-zero))
    where
    -- 一项: 和差分配, 再求和
    inner : ∀ i → sumFin (λ j → ((κ j) ⊕ negate (κ' j)) ⊗ (ra ρ i (rows j))) ≡ ((φ κ i) ⊕ negate (φ κ' i))
    inner i =
      trans (sumFin-cong (λ j → TritSolver.solve 3 (λ x y q → ((x :+ :- y) :* q) := ((x :* q) :+ :- (y :* q))) refl (κ j) (κ' j) (ra ρ i (rows j))))
            (trans (sumFin-add (λ j → (κ j) ⊗ (ra ρ i (rows j))) (λ j → negate ((κ' j) ⊗ (ra ρ i (rows j)))))
                  (cong (λ q → (φ κ i) ⊕ q) (sumFin-neg (λ j → (κ' j) ⊗ (ra ρ i (rows j))))))
    -- 两边的系数相同 ⟹ 差为零
    h′ : ∀ i → ((φ κ i) ⊕ negate (φ κ' i)) ≡ T₀
    h′ i = trans (cong (λ q → q ⊕ negate (φ κ' i)) (h i)) (TritSolver.solve 1 (λ x → (x :+ :- x) := conₜ T₀) refl (φ κ' i))

  inj′ : ∀ κ κ' → (∀ i → (φ κ) i ≡ (φ κ') i) → ∀ j → (κ j) ≡ (κ' j)
  inj′ κ κ' h j =
    trans (TritSolver.solve 2 (λ x y → x := (y :+ (x :+ :- y))) refl (κ j) (κ' j))
          (trans (cong (λ q → (κ' j) ⊕ q) (inj (λ k → (κ k) ⊕ negate (κ' k)) (diff-is-zero κ κ' h) j))
                (⊕-identityʳ (κ' j)))

-- 沿第二变元切开
rows-bound-y : ∀ {X Y Z r b} (T : X → Y → Z → Trit) (ρ : RankLE X Y Z T r) (rows : Fin b → Y) →
  (∀ κ → (∀ x z → sumFin (λ j → (κ j) ⊗ (T x (rows j) z)) ≡ T₀) → ∀ j → (κ j) ≡ T₀) → b ≤ r
rows-bound-y {X} {Y} {Z} {r} {b} T ρ rows inj =
  rows-bound (λ y x z → T x y z) (rank-swap T ρ) rows (λ κ h → inj κ (λ x z → h x z))

--------------------------------------------------------------------------------
-- §4 一级回溯: 取一个非零项, 用它的候选超平面消掉
