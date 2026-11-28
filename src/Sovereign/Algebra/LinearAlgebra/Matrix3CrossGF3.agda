{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3CrossGF3
-- M30（第二块）: 交叉子式与九个位置的行列式恒等式 —— F-T5b（秩函数 + 上界一侧）秩 2 情形要用的那条（2026-11-28 登记）。
--
-- 数学背景
--   固定主元 (r, c), 记 a = A(r,c)。交叉子式（行 r p、列 c q）
--       xminor A r c p q = a·A(p,q) − A(p,c)·A(r,q)。
--   设 S = {0,1,2} ∖ {r}、T = {0,1,2} ∖ {c}（各按升序）。恒等式
--       xminor(S₀,T₀)·xminor(S₁,T₁) − xminor(S₀,T₁)·xminor(S₁,T₀) = (−1)^{r+c}·a·det A
--   是无前提的九元多项式恒等式, 九个位置各一条, 都整条交给 TritSolver。
--   符号 (−1)^{r+c} 不可省: 我手推 (0,0) 位置时以为右边就是 a·det A, 全枚举（oracle 己）指出奇合位置要带负号。
--   由此立得 cross-det-0: det A = 0 ⟹ 以 (r, c) 为主元的 2×2 交叉子式块的行列式为零。
--
-- 它在 5b 里的用法 [数学说明, 内核里没有: 属 5b 余下部分]
--   消元块 B′(p,q) = A(p,q) − A(p,c)·a⁻¹·A(r,q)（p ≠ r, q ≠ c）满足 B′ = a⁻¹·xminor,
--   所以 det B′ = 0, B′ 是秩一的 2×2 矩阵; 于是 A = (e_r + k) ⊗ row_r(A) + u ⊗ v 是两片。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · xminor; o₀ / o₁（{0,1,2} 去掉 r 之后剩下的两个指标, 升序）;
--   · ★ cross-det-r-c（九条; 标记块, 由 oracle --emit-cross 生成, 缺省运行逐字对账）;
--   · xminor-minor（交叉子式就是二阶子式 minor₂ A r p c q）、xminor-rank₁（秩一矩阵的交叉子式全为零）;
--   · ★★ cross-det-0 : det₃ A ≡ T₀ → xminor 块的行列式 ≡ T₀（对任意主元 r、c）。
--
-- 诚实边界
--   · 本件不改进任何下界, 没有定义「秩」, 没有给出任何矩阵的分解。
--   · cross-det-0 的前提里没有「A(r,c) ≠ 0」: 恒等式对任意 (r, c) 成立, 主元非零到 5b 余下部分才用到。
--
-- 复用（先查后写）: Mat₃ / det₃（Matrix3DetGF3, M29）; TritSolver（RingTheory/TritStdlibRing）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3CrossGF3 where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂)

open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate; ⊗-zeroʳ; ⊗-comm)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)

--------------------------------------------------------------------------------
-- §1 交叉子式
--------------------------------------------------------------------------------

-- 以 (r, c) 为主元: 行 (r, p)、列 (c, q) 的交叉子式 a·A(p,q) − A(p,c)·A(r,q), a = A(r,c)
xminor : Mat₃ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Trit
xminor A r c p q = (A r c ⊗ A p q) ⊕ negate (A p c ⊗ A r q)

-- {0,1,2} 去掉 r 之后剩下的两个指标, 升序
o₀ o₁ : Fin 3 → Fin 3
o₀ fzero = fsuc fzero
o₀ (fsuc fzero) = fzero
o₀ (fsuc (fsuc fzero)) = fzero
o₁ fzero = fsuc (fsuc fzero)
o₁ (fsuc fzero) = fsuc (fsuc fzero)
o₁ (fsuc (fsuc fzero)) = fsuc fzero

--------------------------------------------------------------------------------
-- §2 ★ 九个位置的行列式恒等式（标记块: 由 engineering/oracle_matrix_rank3_gf3.py --emit-cross 生成）
--------------------------------------------------------------------------------

-- BEGIN cross-det —— 由 engineering/oracle_matrix_rank3_gf3.py --emit-cross 生成, 勿手改
-- 位置 (r, c) = (0, 0)
cross-det-0-0 : ∀ (A : Mat₃) →
  ((xminor A fzero fzero (fsuc fzero) (fsuc fzero) ⊗ xminor A fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊕ negate (xminor A fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) ⊗ xminor A fzero fzero (fsuc (fsuc fzero)) (fsuc fzero))) ≡ (A fzero fzero ⊗ det₃ A)
cross-det-0-0 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₁ :* x₅) :+ :- (x₄ :* x₂)) :* ((x₁ :* x₉) :+ :- (x₇ :* x₃))) :+ :- (((x₁ :* x₆) :+ :- (x₄ :* x₃)) :* ((x₁ :* x₈) :+ :- (x₇ :* x₂))) :=
     (x₁ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (0, 1)  奇合: 右边带负号
cross-det-0-1 : ∀ (A : Mat₃) →
  ((xminor A fzero (fsuc fzero) (fsuc fzero) fzero ⊗ xminor A fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊕ negate (xminor A fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) ⊗ xminor A fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero)) ≡ negate (A fzero (fsuc fzero) ⊗ det₃ A)
cross-det-0-1 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₂ :* x₄) :+ :- (x₅ :* x₁)) :* ((x₂ :* x₉) :+ :- (x₈ :* x₃))) :+ :- (((x₂ :* x₆) :+ :- (x₅ :* x₃)) :* ((x₂ :* x₇) :+ :- (x₈ :* x₁))) :=
     :- (x₂ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (0, 2)
cross-det-0-2 : ∀ (A : Mat₃) →
  ((xminor A fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero ⊗ xminor A fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero)) ⊕ negate (xminor A fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) ⊗ xminor A fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero)) ≡ (A fzero (fsuc (fsuc fzero)) ⊗ det₃ A)
cross-det-0-2 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₃ :* x₄) :+ :- (x₆ :* x₁)) :* ((x₃ :* x₈) :+ :- (x₉ :* x₂))) :+ :- (((x₃ :* x₅) :+ :- (x₆ :* x₂)) :* ((x₃ :* x₇) :+ :- (x₉ :* x₁))) :=
     (x₃ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (1, 0)  奇合: 右边带负号
cross-det-1-0 : ∀ (A : Mat₃) →
  ((xminor A (fsuc fzero) fzero fzero (fsuc fzero) ⊗ xminor A (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊕ negate (xminor A (fsuc fzero) fzero fzero (fsuc (fsuc fzero)) ⊗ xminor A (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc fzero))) ≡ negate (A (fsuc fzero) fzero ⊗ det₃ A)
cross-det-1-0 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₄ :* x₂) :+ :- (x₁ :* x₅)) :* ((x₄ :* x₉) :+ :- (x₇ :* x₆))) :+ :- (((x₄ :* x₃) :+ :- (x₁ :* x₆)) :* ((x₄ :* x₈) :+ :- (x₇ :* x₅))) :=
     :- (x₄ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (1, 1)
cross-det-1-1 : ∀ (A : Mat₃) →
  ((xminor A (fsuc fzero) (fsuc fzero) fzero fzero ⊗ xminor A (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊕ negate (xminor A (fsuc fzero) (fsuc fzero) fzero (fsuc (fsuc fzero)) ⊗ xminor A (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) fzero)) ≡ (A (fsuc fzero) (fsuc fzero) ⊗ det₃ A)
cross-det-1-1 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₅ :* x₁) :+ :- (x₂ :* x₄)) :* ((x₅ :* x₉) :+ :- (x₈ :* x₆))) :+ :- (((x₅ :* x₃) :+ :- (x₂ :* x₆)) :* ((x₅ :* x₇) :+ :- (x₈ :* x₄))) :=
     (x₅ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (1, 2)  奇合: 右边带负号
cross-det-1-2 : ∀ (A : Mat₃) →
  ((xminor A (fsuc fzero) (fsuc (fsuc fzero)) fzero fzero ⊗ xminor A (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero)) ⊕ negate (xminor A (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc fzero) ⊗ xminor A (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero)) ≡ negate (A (fsuc fzero) (fsuc (fsuc fzero)) ⊗ det₃ A)
cross-det-1-2 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₆ :* x₁) :+ :- (x₃ :* x₄)) :* ((x₆ :* x₈) :+ :- (x₉ :* x₅))) :+ :- (((x₆ :* x₂) :+ :- (x₃ :* x₅)) :* ((x₆ :* x₇) :+ :- (x₉ :* x₄))) :=
     :- (x₆ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (2, 0)
cross-det-2-0 : ∀ (A : Mat₃) →
  ((xminor A (fsuc (fsuc fzero)) fzero fzero (fsuc fzero) ⊗ xminor A (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc (fsuc fzero))) ⊕ negate (xminor A (fsuc (fsuc fzero)) fzero fzero (fsuc (fsuc fzero)) ⊗ xminor A (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc fzero))) ≡ (A (fsuc (fsuc fzero)) fzero ⊗ det₃ A)
cross-det-2-0 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₇ :* x₂) :+ :- (x₁ :* x₈)) :* ((x₇ :* x₆) :+ :- (x₄ :* x₉))) :+ :- (((x₇ :* x₃) :+ :- (x₁ :* x₉)) :* ((x₇ :* x₅) :+ :- (x₄ :* x₈))) :=
     (x₇ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (2, 1)  奇合: 右边带负号
cross-det-2-1 : ∀ (A : Mat₃) →
  ((xminor A (fsuc (fsuc fzero)) (fsuc fzero) fzero fzero ⊗ xminor A (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero))) ⊕ negate (xminor A (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc (fsuc fzero)) ⊗ xminor A (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) fzero)) ≡ negate (A (fsuc (fsuc fzero)) (fsuc fzero) ⊗ det₃ A)
cross-det-2-1 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₈ :* x₁) :+ :- (x₂ :* x₇)) :* ((x₈ :* x₆) :+ :- (x₅ :* x₉))) :+ :- (((x₈ :* x₃) :+ :- (x₂ :* x₉)) :* ((x₈ :* x₄) :+ :- (x₅ :* x₇))) :=
     :- (x₈ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (2, 2)
cross-det-2-2 : ∀ (A : Mat₃) →
  ((xminor A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero fzero ⊗ xminor A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero)) ⊕ negate (xminor A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc fzero) ⊗ xminor A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) fzero)) ≡ (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) ⊗ det₃ A)
cross-det-2-2 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₉ :* x₁) :+ :- (x₃ :* x₇)) :* ((x₉ :* x₅) :+ :- (x₆ :* x₈))) :+ :- (((x₉ :* x₂) :+ :- (x₃ :* x₈)) :* ((x₉ :* x₄) :+ :- (x₆ :* x₇))) :=
     (x₉ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- END cross-det

--------------------------------------------------------------------------------
-- §3 交叉子式就是二阶子式; 秩一矩阵的交叉子式全为零
--------------------------------------------------------------------------------

-- 交叉子式 xminor A r c p q 就是二阶子式 minor₂ A r p c q（第二个乘积里两个因子交换了次序）
xminor-minor : ∀ (A : Mat₃) (r c p q : Fin 3) → xminor A r c p q ≡ minor₂ A r p c q
xminor-minor A r c p q = cong₂ _⊕_ (refl {x = A r c ⊗ A p q}) (cong negate (⊗-comm (A p c) (A r q)))

-- 秩一矩阵的交叉子式全为零（由 Matrix3DetGF3 的 minor₂-rank₁）
xminor-rank₁ : ∀ (u v : Fin 3 → Trit) (r c p q : Fin 3) → xminor (λ i j → (u i) ⊗ (v j)) r c p q ≡ T₀
xminor-rank₁ u v r c p q = trans (xminor-minor (λ i j → (u i) ⊗ (v j)) r c p q) (minor₂-rank₁ u v r p c q)

--------------------------------------------------------------------------------
-- §4 ★★ 行列式为零 ⟹ 交叉子式块的行列式为零
--------------------------------------------------------------------------------

-- v ≡ T₀ ⟹ (p ⊗ v) ≡ T₀
⊗-zero-of : ∀ (p v : Trit) → v ≡ T₀ → (p ⊗ v) ≡ T₀
⊗-zero-of p v h = trans (cong (λ w → (p ⊗ w)) h) (⊗-zeroʳ p)

-- v ≡ T₀ ⟹ negate (p ⊗ v) ≡ T₀
neg-⊗-zero-of : ∀ (p v : Trit) → v ≡ T₀ → negate (p ⊗ v) ≡ T₀
neg-⊗-zero-of p v h = trans (cong (λ w → negate ((p ⊗ w))) h) (cong negate (⊗-zeroʳ p))

-- ★★ 对任意主元 (r, c): det A = 0 ⟹ 以它为主元的 2×2 交叉子式块的行列式为零
cross-det-0 : ∀ (A : Mat₃) (r c : Fin 3) → det₃ A ≡ T₀ →
  ((xminor A r c (o₀ r) (o₀ c) ⊗ xminor A r c (o₁ r) (o₁ c)) ⊕
   negate (xminor A r c (o₀ r) (o₁ c) ⊗ xminor A r c (o₁ r) (o₀ c))) ≡ T₀
-- 偶合位置 (r + c 为偶数): 右边是 a ⊗ det₃ A
cross-det-0 A fzero fzero h = trans (cross-det-0-0 A) (⊗-zero-of (A fzero fzero) (det₃ A) h)
cross-det-0 A fzero (fsuc (fsuc fzero)) h =
  trans (cross-det-0-2 A) (⊗-zero-of (A fzero (fsuc (fsuc fzero))) (det₃ A) h)
cross-det-0 A (fsuc fzero) (fsuc fzero) h =
  trans (cross-det-1-1 A) (⊗-zero-of (A (fsuc fzero) (fsuc fzero)) (det₃ A) h)
cross-det-0 A (fsuc (fsuc fzero)) fzero h =
  trans (cross-det-2-0 A) (⊗-zero-of (A (fsuc (fsuc fzero)) fzero) (det₃ A) h)
cross-det-0 A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) h =
  trans (cross-det-2-2 A) (⊗-zero-of (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) (det₃ A) h)
-- 奇合位置 (r + c 为奇数): 右边是 negate (a ⊗ det₃ A)
cross-det-0 A fzero (fsuc fzero) h = trans (cross-det-0-1 A) (neg-⊗-zero-of (A fzero (fsuc fzero)) (det₃ A) h)
cross-det-0 A (fsuc fzero) fzero h = trans (cross-det-1-0 A) (neg-⊗-zero-of (A (fsuc fzero) fzero) (det₃ A) h)
cross-det-0 A (fsuc fzero) (fsuc (fsuc fzero)) h =
  trans (cross-det-1-2 A) (neg-⊗-zero-of (A (fsuc fzero) (fsuc (fsuc fzero))) (det₃ A) h)
cross-det-0 A (fsuc (fsuc fzero)) (fsuc fzero) h =
  trans (cross-det-2-1 A) (neg-⊗-zero-of (A (fsuc (fsuc fzero)) (fsuc fzero)) (det₃ A) h)
