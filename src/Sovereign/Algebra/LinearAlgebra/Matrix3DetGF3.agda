{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
-- M29: 3×3 矩阵的行列式与子式 —— 秩一矩阵、两个秩一矩阵之和拼不出什么（立项书 F-T5 第一步, 2026-11-28 登记）。
--
-- 数学背景
--   把 3×3 矩阵看成九个数 a b c / d e f / g h i。行列式（Sarrus 展开式）
--       det₃ = aei + bfg + cdh − ceg − bdi − afh,
--   取行 i k、列 j l 的 2×2 子式 minor₂ A i k j l = A(i,j)·A(k,l) − A(i,l)·A(k,j)。
--   「片」指秩一矩阵 u ⊗ v := (u(i)·v(j))_{ij}。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · 定义 det₃ / minor₂; 外延性 det₃-ext / minor₂-ext（点态相等 ⟹ 行列式 / 子式相等）;
--   · minor₂-rank₁: 秩一矩阵的每个 2×2 子式为零;
--   · det₃-rank₁: 秩一矩阵的行列式为零;
--   · ★ det₃-sum₂: 两个秩一矩阵之和的行列式为零。它是 12 个变量上的无前提环恒等式, 整条交给
--     TritSolver（按 det₉ 展开是 6 × 2³ = 48 个单项式）。内核里没有把「交错」「多线性」单独写成定理;
--     那只是这条恒等式成立的数学理由 [直觉·未验证: 未形式化, 要形式化得先有「列的行列式」与两条引理]。
--   · 推论 det₃≠0→¬sum₂ / minor₂≠0→¬rank₁: 行列式非零的矩阵不是两个秩一矩阵之和;
--     有非零 2×2 子式的矩阵不是秩一矩阵。（不足两片的情形补零片即可 —— 零矩阵 0 ⊗ 0 是秩一矩阵,
--     所以这两条分别就是「至少三片」「至少两片」。）
--   · 锐性 I₃-¬sum₂: 单位阵不是两个秩一矩阵之和, 所以 det₃-sum₂ 不能改进成「三片」。
--
-- 它在整个路线里的位置
--   这是「秩」的下界一侧: 一个矩阵能写成的秩一片数有下限。M27（TensorRankBudgetGF3）证的是
--   「首因子由 N 个片拼成 ⟹ n³ ≤ N」; 把 N 换成 Σ 秩, 要对每个首因子逐项用 det₃-sum₂ / minor₂-rank₁
--   把片数压到秩 —— 那是下一步, 本件不做。
--
-- 诚实边界
--   · 本件不改进任何张量秩的下界, 也没有定义「秩」。「每个矩阵都能用 rank 片拼成」（上界方向, 闭式分解）
--     与「Σ 秩 ≤ 片数」的聚合都不在本件。
--   · 3×3 专用的 Sarrus 形式, 不是泛型 n 的 Leibniz 行列式。
--   · 数值侧的对应是 engineering/oracle_matrix_rank3_gf3.py（全枚举: 3⁹ 个矩阵上「行列式–子式层级」
--     与 RREF 秩逐个相同、分布 (1, 338, 8112, 11232); 27⁴ 组两片之和零违例; Laderman 23 个首因子的
--     层级 = 1 / 2 / 3 各 17 / 4 / 2 项）。那是数值事实, 不是证明。
--
-- 复用（先查后写）
--   · TritSolver（RingTheory/TritStdlibRing; TensorRankBudgetGF3、TensorRankHK2GF3 的先例）;
--   · δc（GF3Dim 的 Kronecker δ）当单位阵, 不另写九个子句;
--   · 库内已有的 3×3 行列式: Application/Problems/PvsNP/Complexity3.det3（自带 M3 记录, L2 不能反向
--     import L4）与 GF9Matrix.det3-gf9（GF(9) 上）, 都用不上。
--
-- 工程注记
--   · Trit 的 ⊕ ⊗ 没有 fixity 声明: 三项以上的链 a ⊕ b ⊕ c 解析失败（NoParseForApplication）, 必须逐层加括号。
--   · det₃-rank₁ / det₃-sum₂ 在下面的标记块里, 由 oracle 的 --emit-solver 生成; 缺省运行 oracle 时
--     与文件里的块逐字对账。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)
open import Relation.Nullary using (¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)

--------------------------------------------------------------------------------
-- §1 定义
--------------------------------------------------------------------------------

-- 3×3 矩阵: 按行、列查表的函数
Mat₃ : Set
Mat₃ = Fin 3 → Fin 3 → Trit

-- 九个数 a b c / d e f / g h i 上的行列式（Sarrus 展开式）
det₉ : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit
det₉ a b c d e f g h i =
  ((((a ⊗ e) ⊗ i) ⊕ ((b ⊗ f) ⊗ g)) ⊕ ((c ⊗ d) ⊗ h)) ⊕
  negate ((((c ⊗ e) ⊗ g) ⊕ ((b ⊗ d) ⊗ i)) ⊕ ((a ⊗ f) ⊗ h))

det₃ : Mat₃ → Trit
det₃ A =
  det₉ (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero)))
       (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero)))
       (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 2×2 子式: 取行 i k、列 j l
minor₂ : Mat₃ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Trit
minor₂ A i k j l = (A i j ⊗ A k l) ⊕ negate (A i l ⊗ A k j)

--------------------------------------------------------------------------------
-- §2 外延性
--------------------------------------------------------------------------------

-- 四元函数的同余（四个实参分别点态相等; 全取 refl 时两边合一）
cong₄ : (f : Trit → Trit → Trit → Trit → Trit) →
        ∀ {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄} →
        p₁ ≡ q₁ → p₂ ≡ q₂ → p₃ ≡ q₃ → p₄ ≡ q₄ → f p₁ p₂ p₃ p₄ ≡ f q₁ q₂ q₃ q₄
cong₄ f refl refl refl refl = refl

-- 九元函数的同余
cong₉ : (f : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit) →
        ∀ {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ p₅ q₅ p₆ q₆ p₇ q₇ p₈ q₈ p₉ q₉} →
        p₁ ≡ q₁ → p₂ ≡ q₂ → p₃ ≡ q₃ → p₄ ≡ q₄ → p₅ ≡ q₅ → p₆ ≡ q₆ → p₇ ≡ q₇ → p₈ ≡ q₈ → p₉ ≡ q₉ →
        f p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ ≡ f q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ q₉
cong₉ f refl refl refl refl refl refl refl refl refl = refl

-- 点态相等的矩阵, 行列式相等
det₃-ext : ∀ {A B : Mat₃} → (∀ i j → A i j ≡ B i j) → det₃ A ≡ det₃ B
det₃-ext h =
  cong₉ det₉ (h fzero fzero) (h fzero (fsuc fzero)) (h fzero (fsuc (fsuc fzero)))
             (h (fsuc fzero) fzero) (h (fsuc fzero) (fsuc fzero)) (h (fsuc fzero) (fsuc (fsuc fzero)))
             (h (fsuc (fsuc fzero)) fzero) (h (fsuc (fsuc fzero)) (fsuc fzero)) (h (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 点态相等的矩阵, 每个子式相等
minor₂-ext : ∀ {A B : Mat₃} (i k j l : Fin 3) → (∀ p q → A p q ≡ B p q) → minor₂ A i k j l ≡ minor₂ B i k j l
minor₂-ext i k j l h = cong₄ (λ p q r s → (p ⊗ s) ⊕ negate (q ⊗ r)) (h i j) (h i l) (h k j) (h k l)

--------------------------------------------------------------------------------
-- §3 秩一矩阵与两片之和（标记块: 由 engineering/oracle_matrix_rank3_gf3.py --emit-solver 生成）
--------------------------------------------------------------------------------

-- BEGIN det-solver —— 由 engineering/oracle_matrix_rank3_gf3.py --emit-solver 生成, 勿手改
-- 秩一矩阵的行列式为零（6 个变量）
det₃-rank₁ : ∀ (u v : Fin 3 → Trit) → det₃ (λ i j → u i ⊗ v j) ≡ T₀
det₃-rank₁ u v =
  TritSolver.solve 6
    (λ x₁ x₂ x₃ x₄ x₅ x₆ →
     (((x₁ :* x₄) :* (x₂ :* x₅)) :* (x₃ :* x₆)
   :+ ((x₁ :* x₅) :* (x₂ :* x₆)) :* (x₃ :* x₄)
   :+ ((x₁ :* x₆) :* (x₂ :* x₄)) :* (x₃ :* x₅)
     ) :+
   :-      (((x₁ :* x₆) :* (x₂ :* x₅)) :* (x₃ :* x₄)
   :+ ((x₁ :* x₅) :* (x₂ :* x₄)) :* (x₃ :* x₆)
   :+ ((x₁ :* x₄) :* (x₂ :* x₆)) :* (x₃ :* x₅)
     ) :=
     conₜ T₀)
    refl
    (u fzero) (u (fsuc fzero)) (u (fsuc (fsuc fzero)))
    (v fzero) (v (fsuc fzero)) (v (fsuc (fsuc fzero)))

-- ★ 两个秩一矩阵之和的行列式为零（12 个变量）
det₃-sum₂ : ∀ (u₀ u₁ v₀ v₁ : Fin 3 → Trit) → det₃ (λ i j → (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j)) ≡ T₀
det₃-sum₂ u₀ u₁ v₀ v₁ =
  TritSolver.solve 12
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ →
     ((((x₁ :* x₇) :+ (x₄ :* x₁₀)) :* ((x₂ :* x₈) :+ (x₅ :* x₁₁))) :* ((x₃ :* x₉) :+ (x₆ :* x₁₂))
   :+ (((x₁ :* x₈) :+ (x₄ :* x₁₁)) :* ((x₂ :* x₉) :+ (x₅ :* x₁₂))) :* ((x₃ :* x₇) :+ (x₆ :* x₁₀))
   :+ (((x₁ :* x₉) :+ (x₄ :* x₁₂)) :* ((x₂ :* x₇) :+ (x₅ :* x₁₀))) :* ((x₃ :* x₈) :+ (x₆ :* x₁₁))
     ) :+
   :-      ((((x₁ :* x₉) :+ (x₄ :* x₁₂)) :* ((x₂ :* x₈) :+ (x₅ :* x₁₁))) :* ((x₃ :* x₇) :+ (x₆ :* x₁₀))
   :+ (((x₁ :* x₈) :+ (x₄ :* x₁₁)) :* ((x₂ :* x₇) :+ (x₅ :* x₁₀))) :* ((x₃ :* x₉) :+ (x₆ :* x₁₂))
   :+ (((x₁ :* x₇) :+ (x₄ :* x₁₀)) :* ((x₂ :* x₉) :+ (x₅ :* x₁₂))) :* ((x₃ :* x₈) :+ (x₆ :* x₁₁))
     ) :=
     conₜ T₀)
    refl
    (u₀ fzero) (u₀ (fsuc fzero)) (u₀ (fsuc (fsuc fzero)))
    (u₁ fzero) (u₁ (fsuc fzero)) (u₁ (fsuc (fsuc fzero)))
    (v₀ fzero) (v₀ (fsuc fzero)) (v₀ (fsuc (fsuc fzero)))
    (v₁ fzero) (v₁ (fsuc fzero)) (v₁ (fsuc (fsuc fzero)))
-- END det-solver

-- ① 秩一矩阵的每个 2×2 子式为零
minor₂-rank₁ : ∀ (u v : Fin 3 → Trit) (i k j l : Fin 3) → minor₂ (λ p q → u p ⊗ v q) i k j l ≡ T₀
minor₂-rank₁ u v i k j l =
  TritSolver.solve 4
    (λ a b c d → ((a :* b) :* (c :* d)) :+ :- ((a :* d) :* (c :* b)) := conₜ T₀)
    refl (u i) (v j) (u k) (v l)

--------------------------------------------------------------------------------
-- §4 推论: 「拼不出」
--------------------------------------------------------------------------------

-- 行列式非零的矩阵不是两个秩一矩阵之和
det₃≠0→¬sum₂ : ∀ (u₀ u₁ v₀ v₁ : Fin 3 → Trit) (A : Mat₃) → det₃ A ≢ T₀ →
               ¬ (∀ i j → A i j ≡ (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j))
det₃≠0→¬sum₂ u₀ u₁ v₀ v₁ A d h = d (trans (det₃-ext h) (det₃-sum₂ u₀ u₁ v₀ v₁))

-- 有非零 2×2 子式的矩阵不是秩一矩阵
minor₂≠0→¬rank₁ : ∀ (u v : Fin 3 → Trit) (A : Mat₃) (i k j l : Fin 3) → minor₂ A i k j l ≢ T₀ →
                  ¬ (∀ p q → A p q ≡ u p ⊗ v q)
minor₂≠0→¬rank₁ u v A i k j l m h = m (trans (minor₂-ext i k j l h) (minor₂-rank₁ u v i k j l))

--------------------------------------------------------------------------------
-- §5 锐性: 两片不够, 三片够（单位阵）
--------------------------------------------------------------------------------

-- 单位矩阵（Kronecker δ）
I₃ : Mat₃
I₃ = δc

det₃-I₃ : det₃ I₃ ≡ T₁
det₃-I₃ = refl

-- 单位阵不是两个秩一矩阵之和
I₃-¬sum₂ : ∀ (u₀ u₁ v₀ v₁ : Fin 3 → Trit) → ¬ (∀ i j → I₃ i j ≡ (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j))
I₃-¬sum₂ u₀ u₁ v₀ v₁ = det₃≠0→¬sum₂ u₀ u₁ v₀ v₁ I₃ (λ ())
