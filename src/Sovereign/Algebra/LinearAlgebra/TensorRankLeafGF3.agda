{-# OPTIONS --rewriting --guardedness #-}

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
--   · §6 ★ degen（退化: 限制到由系数给出的子空间）;
--   · §7 pick₃、vec-ext、all-zero、tab-eq（查表小引理; vec₃ 取自 TensorRankLadermanPiecesGF3）。
--
-- 诚实边界
--   · 本件只有通用的引理, 不含任何具体轨道; 具体轨道在 M46（degenerate 轨道 19 / 22、一级回溯轨道 28 / 63）。
--   · 一般深度的回溯树在 M47（TensorRankTreeGF3, 叶子的 mask 取整条路径的情形; 339 条里这样的有 52 条,
--     其中深度 ≥ 2 的 20 条）, 实例在 M48（轨道 11, 深度 7）。mask 只取路径一部分的 287 条还没有引理。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: RankLE·rank-pull·rank-restrict·rank-swap(TensorRankIndexGF3, M22) /
--   rank-drop·rank-cong·sumFin-nonzero·sumFin-scale·sumFin-swap-lin(TensorRankAlgebraGF3, M23) /
--   sumFin-combine·sumFin-⊗ʳ(TensorRankPowGF3) / lin-dim·par·TB(Matrix3SubspaceGF3, M38) /
--   SL·SL-eval(Matrix3HyperplaneGF3, M36) / δc·sumFin-δ(GF3Dim) / δc-sym(TensorRankFlattenGF3) /
--   sumFin·sumFin-cong·sumFin-zero(GF3LaplacianN) / sumFin-add(GF3RankNullity) /
--   remQuot(Data.Fin) / remQuot-combine·combine-surjective(Data.Fin.Properties) / TritSolver(RingTheory/TritStdlibRing) /
--   vec₃(TensorRankLadermanPiecesGF3) / SL-cong(Matrix3HyperplaneGF3)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL; SL-eval; SL-cong)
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
  ∀ (a : Fin d → Trit) (μ : Trit) → (∀ k → (a k) ≡ (μ ⊗ (ω k))) → ∀ j → sumFin (λ k → (A j k) ⊗ (a k)) ≡ T₀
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
  (∀ (κ : Fin b → Trit) → (∀ y z → sumFin (λ j → (κ j) ⊗ (T (rows j) y z)) ≡ T₀) → ∀ j → (κ j) ≡ T₀) → b ≤ r
rows-bound {X} {Y} {Z} {r} {b} T ρ rows inj = lin-dim φ inj′
  where
  φ : (Fin b → Trit) → (Fin r → Trit)
  φ κ i = sumFin (λ j → (κ j) ⊗ (ra ρ i (rows j)))

  R : Fin r → Y → Z → Trit
  R i y z = (rb ρ i y) ⊗ (rc ρ i z)

  -- 两个线性组合之差在每一行上恒零
  diff-is-zero : ∀ (κ κ' : Fin b → Trit) → (∀ i → (φ κ) i ≡ (φ κ') i) → ∀ (y : Y) (z : Z) →
    sumFin (λ j → ((κ j) ⊕ negate (κ' j)) ⊗ (T (rows j) y z)) ≡ T₀
  diff-is-zero κ κ' h y z =
    trans (sumFin-cong (λ j → cong (λ q → ((κ j) ⊕ negate (κ' j)) ⊗ q) (sym (rank-eq ρ (rows j) y z))))
          (trans (sumFin-swap-lin b r (λ j → (κ j) ⊕ negate (κ' j)) (λ i j → ra ρ i (rows j)) (λ i → R i y z))
                (trans (sumFin-cong (λ i → trans (cong (fact i) (inner i))
                                          (trans (cong (fact i) (h′ i)) (⊗-zeroˡ (R i y z)))))
                      (sumFin-zero {r})))
    where
    -- 与第二因子的乘积（类型写明, 免得 λ 的 binder 留下元变量）
    fact : Fin r → Trit → Trit
    fact i q = q ⊗ (R i y z)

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
  (∀ (κ : Fin b → Trit) → (∀ x z → sumFin (λ j → (κ j) ⊗ (T x (rows j) z)) ≡ T₀) → ∀ j → (κ j) ≡ T₀) → b ≤ r
rows-bound-y {X} {Y} {Z} {r} {b} T ρ rows inj =
  rows-bound (λ y x z → T x y z) (rank-swap T ρ) rows (λ κ h → inj κ (λ x z → h x z))

--------------------------------------------------------------------------------
-- §4 一级回溯: 取一个非零项, 用它的候选超平面消掉
--------------------------------------------------------------------------------

-- T 非零; 每个有一个非零分量的向量 a 都与某条候选 ω i 成比例; 每个超平面（基 A i 的行都与 ω i 正交）上至少 b 项。
-- 结论: T 至少 1 + b 项。
bt₁ : ∀ {d e N} {Y Z} (T : Fin d → Y → Z → Trit) (ω : Fin N → Fin d → Trit) (A : Fin N → Fin e → Fin d → Trit) (b : ℕ) →
  (∀ i j → sumFin (λ k → (A i j k) ⊗ (ω i k)) ≡ T₀) →
  (∀ i {r} → RankLE (Fin e) Y Z (λ j y z → sumFin (λ k → (A i j k) ⊗ (T k y z))) r → b ≤ r) →
  (∀ (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀) → Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))) →
  ∀ (k₀ : Fin d) (y₀ : Y) (z₀ : Z) → (T k₀ y₀ z₀) ≢ T₀ →
  ∀ r → RankLE (Fin d) Y Z T r → suc b ≤ r
bt₁ {d} {e} {N} {Y} {Z} T ω A b orth hyp cov k₀ y₀ z₀ nz zero ρ = ⊥-elim (nz (sym (rank-eq ρ k₀ y₀ z₀)))
bt₁ {d} {e} {N} {Y} {Z} T ω A b orth hyp cov k₀ y₀ z₀ nz (suc r) ρ = s≤s (hyp i ρ′)
  where
  term : Fin (suc r) → Trit
  term i = (ra ρ i k₀) ⊗ ((rb ρ i y₀) ⊗ (rc ρ i z₀))

  nz-sum : sumFin term ≢ T₀
  nz-sum h = nz (trans (sym (rank-eq ρ k₀ y₀ z₀)) h)

  i₀ : Fin (suc r)
  i₀ = proj₁ (sumFin-nonzero term nz-sum)

  nz-ra : (ra ρ i₀ k₀) ≢ T₀
  nz-ra = helper (proj₂ (sumFin-nonzero term nz-sum))
    where
    helper : (term i₀) ≢ T₀ → (ra ρ i₀ k₀) ≢ T₀
    helper h eq = h (trans (cong (λ q → q ⊗ ((rb ρ i₀ y₀) ⊗ (rc ρ i₀ z₀))) eq) (⊗-zeroˡ ((rb ρ i₀ y₀) ⊗ (rc ρ i₀ z₀))))

  a : Fin d → Trit
  a = ra ρ i₀

  step : Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))
  step = cov a (k₀ , nz-ra)

  i : Fin N
  i = proj₁ step

  ρ′ : RankLE (Fin e) Y Z (λ j y z → sumFin (λ k → (A i j k) ⊗ (T k y z))) r
  ρ′ = kill-drop T (A i) ρ i₀ (kill (A i) (ω i) (orth i) a (proj₁ (proj₂ step)) (proj₂ (proj₂ step)))

--------------------------------------------------------------------------------
-- §5 ★ 展平 9 的证书格式
--------------------------------------------------------------------------------

-- TH 写在 e 个基向量上, 读法是 TH x (a, b) (k′, k) = [b = k]·Hm x k′ a。
-- 证书: 对每一列 k₀, 选 3 行 (x, k′)（sel）与一个 3×3 矩阵 C, 使 C·(选中的 3 行) = I（cert）。
-- 结论: 9 行 (y 的 9 个点) 线性无关, 所以 TH 沿 y 的展平秩是 9。
module FlattenRows (e : ℕ) (TH : Fin e → Pos 3 → Out 3 → Trit) (Hm : Fin e → Fin 3 → Fin 3 → Trit)
                  (read : ∀ (x : Fin e) (a b k' k : Fin 3) → (TH x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm x k' a)))
                  (sel : Fin 3 → Fin 3 → Fin e × Fin 3)
                  (C : Fin 3 → Fin 3 → Fin 3 → Trit)
                  (cert : ∀ (k₀ q a' : Fin 3) → sumFin (λ r → (C k₀ q r) ⊗ (Hm (proj₁ (sel k₀ r)) (proj₂ (sel k₀ r)) a')) ≡ (δc q a')) where

  rows : Fin 9 → Pos 3
  rows j = remQuot {3} 3 j

  -- 一项: 代入读法, 把 [b = k₀] 换成 [k₀ = b], 再把与 b 无关的因子收进去
  step : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) (x : Fin e) (k' a b : Fin 3) →
    ((κ (combine a b)) ⊗ (TH x (a , b) (k' , k₀))) ≡ ((δc k₀ b) ⊗ ((κ (combine a b)) ⊗ (Hm x k' a)))
  step κ k₀ x k' a b = (trans (cong (λ q → (κ (combine a b)) ⊗ q) (read x a b k' k₀)) (trans (cong (λ q → (κ (combine a b)) ⊗ (q ⊗ (Hm x k' a))) (δc-sym b k₀)) (TritSolver.solve 3 (λ x₁ d h₁ → (x₁ :* (d :* h₁)) := (d :* (x₁ :* h₁))) refl (κ (combine a b)) (δc k₀ b) (Hm x k' a))))

  -- 9 行的线性关系在 (k′, k₀) 处取值: 其余列的项都带 [b = k₀] 因子, 所以只剩这一列
  col-eq : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) (x : Fin e) (k' : Fin 3) → (sumFin (λ j → (κ j) ⊗ (TH x (rows j) (k' , k₀)))) ≡ T₀ →
    sumFin (λ a → (κ (combine a k₀)) ⊗ (Hm x k' a)) ≡ T₀
  col-eq κ k₀ x k' h = trans (sym chain) h
    where
    chain : sumFin (λ j → (κ j) ⊗ (TH x (rows j) (k' , k₀))) ≡ sumFin (λ a → (κ (combine a k₀)) ⊗ (Hm x k' a))
    chain = (trans (sumFin-combine 3 3 (λ j → (κ j) ⊗ (TH x (rows j) (k' , k₀)))) (trans (sumFin-cong (λ a → (sumFin-cong (λ b → (cong (λ q → (κ (combine a b)) ⊗ (TH x q (k' , k₀))) (remQuot-combine a b)))))) (trans (sumFin-cong (λ a → sumFin-cong (λ b → (step κ k₀ x k' a b)))) (sumFin-cong (λ a → sumFin-δ (λ b → (κ (combine a b)) ⊗ (Hm x k' a)) k₀)))))

  -- 一列上的 3 行独立 ⟹ 这一列的 3 个系数为零:
  --   T₀ ≡ Σ_r C_r ⊗ T₀ ≡ Σ_r C_r ⊗ (选中的 3 行各自的方程) ≡ … ≡ Σ_a [q = a] ⊗ κ_a ≡ κ_q
  indep-k : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) → (∀ (x : Fin e) (k' : Fin 3) → sumFin (λ a → (κ (combine a k₀)) ⊗ (Hm x k' a)) ≡ T₀) →
    ∀ (q : Fin 3) → (κ (combine q k₀)) ≡ T₀
  indep-k κ k₀ eqs q = sym chain
    where
    chain : T₀ ≡ (κ (combine q k₀))
    chain = (trans (sym (trans (sumFin-⊗ʳ (λ r → C k₀ q r) T₀) (⊗-zeroʳ (sumFin (λ r → C k₀ q r))))) (trans (sumFin-cong (λ r → (cong (λ q₁ → (C k₀ q r) ⊗ q₁) (sym (eqs (proj₁ (sel k₀ r)) (proj₂ (sel k₀ r))))))) (trans (sumFin-cong (λ r → (cong (λ q₁ → (C k₀ q r) ⊗ q₁) (sumFin-cong (λ a → (⊗-comm (κ (combine a k₀)) (Hm (proj₁ (sel k₀ r)) (proj₂ (sel k₀ r)) a))))))) (trans (sumFin-swap-lin 3 3 (λ r → C k₀ q r) (λ a r → (Hm (proj₁ (sel k₀ r)) (proj₂ (sel k₀ r)) a)) (λ a → (κ (combine a k₀)))) (trans (sumFin-cong (λ a → (cong (λ q₁ → q₁ ⊗ (κ (combine a k₀))) (cert k₀ q a)))) (sumFin-δ (λ a → (κ (combine a k₀))) q))))))

  -- 9 行线性无关
  indep : ∀ (κ : Fin 9 → Trit) → (∀ (x : Fin e) z → sumFin (λ j → (κ j) ⊗ (TH x (rows j) z)) ≡ T₀) → ∀ j → (κ j) ≡ T₀
  indep κ hyp j = go (combine-surjective {3} {3} j)
    where
    go : Σ (Fin 3) (λ a → Σ (Fin 3) (λ b → (combine {3} {3} a b) ≡ j)) → (κ j) ≡ T₀
    go (a , b , hij) = trans (sym (cong κ hij)) (indep-k κ b (λ x k' → col-eq κ b x k' (hyp x (k' , b))) a)

  -- ★ 沿 y 展平秩 9
  bound : ∀ {r} → RankLE (Fin e) (Pos 3) (Out 3) TH r → 9 ≤ r
  bound ρ = rows-bound-y TH ρ rows indep

--------------------------------------------------------------------------------
-- §6 ★ 退化: 限制到由系数给出的子空间
--------------------------------------------------------------------------------

-- 子空间 span{B′ 0, …}, B′ k = Σₘ (s k m)·B m。T_B 限制到它之后仍是 r 项分解。
degen : ∀ {d d′ r} (B : Fin d → Mat₃) (B′ : Fin d′ → Mat₃) (s : Fin d′ → Fin d → Trit) →
  (∀ k i j → (par B (s k)) i j ≡ (B′ k) i j) →
  RankLE (Fin d → Trit) (Pos 3) (Out 3) (TB B) r → RankLE (Fin d′ → Trit) (Pos 3) (Out 3) (TB B′) r
degen B B′ s eq ρ = rank-coef B′ (rank-cong h (rank-restrict (ix B) s (rank-ix B ρ)))
  where
  h : ∀ k y z → (sumFin (λ m → (s k m) ⊗ (ix B m y z))) ≡ (ix B′ k y z)
  h k y z = trans (sym (TB-ix B (s k) y z)) (SL-cong (par B (s k)) (B′ k) y z (eq k))

--------------------------------------------------------------------------------
-- §7 查表小引理
--------------------------------------------------------------------------------

-- vec₃（Trit 上的三点查表）库内已有: TensorRankLadermanPiecesGF3, 本件 import 复用。

-- 任意类型上的三点查表
pick₃ : ∀ {A : Set} → A → A → A → Fin 3 → A
pick₃ x₀ x₁ x₂ fzero = x₀
pick₃ x₀ x₁ x₂ (fsuc fzero) = x₁
pick₃ x₀ x₁ x₂ (fsuc (fsuc fzero)) = x₂

-- 一个向量由它的三个分量确定
vec-ext : ∀ (a : Fin 3 → Trit) (a₀ a₁ a₂ : Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → ∀ (k : Fin 3) → (a k) ≡ (vec₃ a₀ a₁ a₂ k)
vec-ext a a₀ a₁ a₂ e₀ e₁ e₂ fzero = e₀
vec-ext a a₀ a₁ a₂ e₀ e₁ e₂ (fsuc fzero) = e₁
vec-ext a a₀ a₁ a₂ e₀ e₁ e₂ (fsuc (fsuc fzero)) = e₂

-- 三个分量都为零的向量处处为零
all-zero : ∀ (a : Fin 3 → Trit) → (a fzero) ≡ T₀ → (a (fsuc fzero)) ≡ T₀ → (a (fsuc (fsuc fzero))) ≡ T₀ →
  ∀ (k : Fin 3) → (a k) ≡ T₀
all-zero a e₀ e₁ e₂ fzero = e₀
all-zero a e₀ e₁ e₂ (fsuc fzero) = e₁
all-zero a e₀ e₁ e₂ (fsuc (fsuc fzero)) = e₂

-- 分量逐个成比例 ⟹ 与候选成比例
tab-eq : ∀ (a₀ a₁ a₂ μ : Trit) (w : Fin 3 → Trit) → (a₀ ≡ (μ ⊗ (w fzero))) → (a₁ ≡ (μ ⊗ (w (fsuc fzero)))) →
  (a₂ ≡ (μ ⊗ (w (fsuc (fsuc fzero))))) → ∀ (k : Fin 3) → (vec₃ a₀ a₁ a₂ k) ≡ (μ ⊗ (w k))
tab-eq a₀ a₁ a₂ μ w e₀ e₁ e₂ fzero = e₀
tab-eq a₀ a₁ a₂ μ w e₀ e₁ e₂ (fsuc fzero) = e₁
tab-eq a₀ a₁ a₂ μ w e₀ e₁ e₂ (fsuc (fsuc fzero)) = e₂
