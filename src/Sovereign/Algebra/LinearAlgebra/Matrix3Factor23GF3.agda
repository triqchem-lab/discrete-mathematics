{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3Factor23GF3
-- M32（5b ③）: 主元非零且 det A = 0 的 3×3 矩阵是至多两片（2026-11-28 登记）。
--
-- 数学背景
--   设 a = A(r,c) ≠ 0 且 det A = 0。令 k_p = A(p,c)·a⁻¹（p ≠ r）, k_r = 0, 消元块
--       blk(p,q) = A(p,q) − k_p·A(r,q)。
--   ① p ≠ r 时 blk(p,q) = a⁻¹·xminor A r c p q（交叉子式, Matrix3CrossGF3）;
--   ② 所以 blk 在 {0,1,2}∖{r} × {0,1,2}∖{c} 上的 2×2 块行列式为零 —— 那正是 cross-det-0（九个位置带符号的恒等式）;
--   ③ 这个 2×2 块是秩一的（factor₂）, 嵌回 3×3 得 u ⊗ v;
--   ④ A = (e_r + k) ⊗ row_r(A) + u ⊗ v。
--   公式先在全枚举上验证（engineering/oracle_matrix_rank3_gf3.py 的 factor3, 19683 个矩阵）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · dec⊎（Dec → ⊎）、δ-pick（δ 挑选）、o₀ / o₁ 的三条读法、≢→o（不在 {r} 里的指标是 o₀ r 或 o₁ r）;
--   · ★ factor₂₃ : A(r,c) ≠ 0、det₃ A ≡ T₀ ⟹ SumOf 2 A。
--
-- 诚实边界
--   · 本件不改进任何下界, 没有定义「秩」。搜索（找主元、分辨秩 1 与 2）与秩记录 RankF 不在本件。
--   · factor₂₃ 不区分秩 1 与秩 2: 秩 1 的矩阵也会得到两片。
--
-- 复用（先查后写）: factor₂ / ⊗-inv-cancel（Matrix3Factor2GF3）; xminor / o₀ / o₁ / ★★ cross-det-0（Matrix3CrossGF3）;
--   cong₄（Matrix3DetGF3）; δc / δc-self / δc-neq（GF3Dim）; inv3 / p-scale-cancel（GF3RowOps）; SumOf（Matrix3SumOfGF3）。
--
-- 工程注记
--   · 消元系数 k 写成纯算术 k i = (1 − δ(r,i))·A(i,c)·a⁻¹, 不用 with i ≟ r。
--   · ⊗ 对中性参数不归约（T₀ ⊗ x、T₁ ⊗ x、x ⊗ T₀ 都要显式引理）; ⊕ 只有 T₀ ⊕ x 归约。
--   · 不用 with 做情形分解: 被抽象的项的类型里含着 i、j 时（≢→o i r i≢r）, with 会把它们换成新的元变量,
--     在这个上下文里检查器跑不完（实测: 加上 emb-blk 一条, 4 分钟不出结果）。改成把 ⊎ 当参数传给辅助函数去匹配。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3Factor23GF3 where

open import Data.Nat using (zero; suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product using (proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_; negate; ⊕-comm; ⊕-identityʳ; ⊗-identityˡ; ⊗-zeroˡ; ⊗-zeroʳ)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; δc-self; δc-neq)
open import Sovereign.Algebra.LinearAlgebra.GF3RowOps using (inv3; p-scale-cancel)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; cong₄)
open import Sovereign.Algebra.LinearAlgebra.Matrix3CrossGF3 using (xminor; o₀; o₁; cross-det-0)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3 using (SumOf)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3 using (factor₂; ⊗-inv-cancel)

--------------------------------------------------------------------------------
-- §1 δ 挑选与 {0,1,2}∖{r} 的读法
--------------------------------------------------------------------------------

-- i ≢ j ⟹ δ(i,i)·x ⊕ δ(j,i)·y ≡ x
δ-pick : ∀ (i j : Fin 3) (x y : Trit) → i ≢ j → ((δc i i ⊗ x) ⊕ (δc j i ⊗ y)) ≡ x
δ-pick i j x y i≢j =
  trans (cong₂ (λ p q → (p ⊗ x) ⊕ (q ⊗ y)) (δc-self i) (δc-neq j i (λ e → i≢j (sym e))))
  (trans (cong₂ (λ p q → (p ⊕ q)) (⊗-identityˡ x) (⊗-zeroˡ y)) (⊕-identityʳ x))

o₀≢ : ∀ r → o₀ r ≢ r
o₀≢ fzero ()
o₀≢ (fsuc fzero) ()
o₀≢ (fsuc (fsuc fzero)) ()

o₁≢ : ∀ r → o₁ r ≢ r
o₁≢ fzero ()
o₁≢ (fsuc fzero) ()
o₁≢ (fsuc (fsuc fzero)) ()

o₀≢o₁ : ∀ r → o₀ r ≢ o₁ r
o₀≢o₁ fzero ()
o₀≢o₁ (fsuc fzero) ()
o₀≢o₁ (fsuc (fsuc fzero)) ()

-- i ≢ r ⟹ i 是 o₀ r 或 o₁ r
≢→o : ∀ (i r : Fin 3) → i ≢ r → (i ≡ o₀ r) ⊎ (i ≡ o₁ r)
≢→o fzero fzero e = ⊥-elim (e refl)
≢→o fzero (fsuc fzero) _ = inj₁ refl
≢→o fzero (fsuc (fsuc fzero)) _ = inj₁ refl
≢→o (fsuc fzero) fzero _ = inj₁ refl
≢→o (fsuc fzero) (fsuc fzero) e = ⊥-elim (e refl)
≢→o (fsuc fzero) (fsuc (fsuc fzero)) _ = inj₂ refl
≢→o (fsuc (fsuc fzero)) fzero _ = inj₂ refl
≢→o (fsuc (fsuc fzero)) (fsuc fzero) _ = inj₂ refl
≢→o (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) e = ⊥-elim (e refl)

-- Dec → ⊎: 把可判定命题的两种结果当普通参数传, 好在辅助函数里做匹配而不用 with
dec⊎ : ∀ {P : Set} → Dec P → P ⊎ (¬ P)
dec⊎ (yes p) = inj₁ p
dec⊎ (no n) = inj₂ n

--------------------------------------------------------------------------------
-- §2 ★ 主元非零且 det A = 0 ⟹ 至多两片
--------------------------------------------------------------------------------

factor₂₃ : ∀ (A : Mat₃) (r c : Fin 3) → A r c ≢ T₀ → det₃ A ≡ T₀ → SumOf 2 A
factor₂₃ A r c a≢0 det₀ = record { ℓ = ℓ₂ ; rv = rv₂ ; isSum = isSum₂ }
  where
  -- 消元系数: k i = (1 − δ(r,i))·A(i,c)·a⁻¹, 即 k_p = A(p,c)·a⁻¹（p ≠ r）, k_r = 0
  k : Fin 3 → Trit
  k i = (T₁ ⊕ negate (δc r i)) ⊗ ((A i c) ⊗ (inv3 (A r c)))

  -- 消元块: blk(p,q) = A(p,q) − k_p·A(r,q)
  blk : Mat₃
  blk i j = (A i j) ⊕ negate ((k i) ⊗ (A r j))

  k-r : k r ≡ T₀
  k-r = trans (cong (λ e → (T₁ ⊕ negate e) ⊗ ((A r c) ⊗ (inv3 (A r c)))) (δc-self r))
              (⊗-zeroˡ ((A r c) ⊗ (inv3 (A r c))))

  k-o : ∀ i → i ≢ r → k i ≡ (A i c) ⊗ (inv3 (A r c))
  k-o i i≢r =
    trans (cong (λ e → (T₁ ⊕ negate e) ⊗ ((A i c) ⊗ (inv3 (A r c)))) (δc-neq r i (λ e → i≢r (sym e))))
          (⊗-identityˡ ((A i c) ⊗ (inv3 (A r c))))

  -- ① 消元块 = a⁻¹·交叉子式（i ≠ r）
  blk-inv : ∀ i j → i ≢ r → blk i j ≡ (inv3 (A r c)) ⊗ (xminor A r c i j)
  blk-inv i j i≢r =
    trans (sym (p-scale-cancel (A r c) (blk i j) a≢0))
          (cong (λ y → ((inv3 (A r c)) ⊗ y)) step)
    where
    step : (A r c ⊗ blk i j) ≡ xminor A r c i j
    step =
      trans (cong (λ kk → (A r c) ⊗ ((A i j) ⊕ negate ((kk ⊗ (A r j))))) (k-o i i≢r))
      (trans (TritSolver.solve 5 (λ a x p ia q → a :* (x :+ :- ((p :* ia) :* q)) := (a :* x) :+ :- ((a :* (p :* ia)) :* q))
                        refl (A r c) (A i j) (A i c) (inv3 (A r c)) (A r j))
             (cong (λ e → ((A r c ⊗ A i j) ⊕ negate (e ⊗ (A r j)))) (⊗-inv-cancel (A r c) (A i c) a≢0)))

  -- ② 2×2 块的行列式为零: 四项换成 a⁻¹·交叉子式后, 就是 cross-det-0 乘上 (a⁻¹)²
  det-blk : ((blk (o₀ r) (o₀ c) ⊗ blk (o₁ r) (o₁ c)) ⊕ negate (blk (o₀ r) (o₁ c) ⊗ blk (o₁ r) (o₀ c))) ≡ T₀
  det-blk =
    trans (cong₄ (λ p q s t → (p ⊗ q) ⊕ negate (s ⊗ t))
                 (blk-inv (o₀ r) (o₀ c) (o₀≢ r)) (blk-inv (o₁ r) (o₁ c) (o₁≢ r))
                 (blk-inv (o₀ r) (o₁ c) (o₀≢ r)) (blk-inv (o₁ r) (o₀ c) (o₁≢ r)))
    (trans (TritSolver.solve 5 (λ i m₀ m₁ m₂ m₃ → ((i :* m₀) :* (i :* m₁)) :+ :- ((i :* m₂) :* (i :* m₃))
                                             := (i :* i) :* ((m₀ :* m₁) :+ :- (m₂ :* m₃)))
                        refl (inv3 (A r c)) (xminor A r c (o₀ r) (o₀ c)) (xminor A r c (o₁ r) (o₁ c))
                        (xminor A r c (o₀ r) (o₁ c)) (xminor A r c (o₁ r) (o₀ c)))
           (trans (cong (λ e → ((inv3 (A r c) ⊗ (inv3 (A r c))) ⊗ e)) (cross-det-0 A r c det₀))
                  (⊗-zeroʳ ((inv3 (A r c)) ⊗ (inv3 (A r c))))))

  -- ③ 2×2 块是秩一的
  f = factor₂ (blk (o₀ r) (o₀ c)) (blk (o₀ r) (o₁ c)) (blk (o₁ r) (o₀ c)) (blk (o₁ r) (o₁ c)) det-blk

  u₀ u₁ v₀ v₁ : Trit
  u₀ = proj₁ (proj₁ f)
  u₁ = proj₁ (proj₂ (proj₁ f))
  v₀ = proj₁ (proj₂ (proj₂ (proj₁ f)))
  v₁ = proj₂ (proj₂ (proj₂ (proj₁ f)))

  e₁ : blk (o₀ r) (o₀ c) ≡ (u₀ ⊗ v₀)
  e₁ = proj₁ (proj₂ f)
  e₂ : blk (o₀ r) (o₁ c) ≡ (u₀ ⊗ v₁)
  e₂ = proj₁ (proj₂ (proj₂ f))
  e₃ : blk (o₁ r) (o₀ c) ≡ (u₁ ⊗ v₀)
  e₃ = proj₁ (proj₂ (proj₂ (proj₂ f)))
  e₄ : blk (o₁ r) (o₁ c) ≡ (u₁ ⊗ v₁)
  e₄ = proj₂ (proj₂ (proj₂ (proj₂ f)))

  -- 嵌回 3×3: 在第 r 行、第 c 列补零
  u : Fin 3 → Trit
  u i = (δc (o₀ r) i ⊗ u₀) ⊕ (δc (o₁ r) i ⊗ u₁)
  v : Fin 3 → Trit
  v j = (δc (o₀ c) j ⊗ v₀) ⊕ (δc (o₁ c) j ⊗ v₁)

  u-o₀ : u (o₀ r) ≡ u₀
  u-o₀ = δ-pick (o₀ r) (o₁ r) u₀ u₁ (o₀≢o₁ r)
  u-o₁ : u (o₁ r) ≡ u₁
  u-o₁ = trans (⊕-comm (δc (o₀ r) (o₁ r) ⊗ u₀) (δc (o₁ r) (o₁ r) ⊗ u₁))
              (δ-pick (o₁ r) (o₀ r) u₁ u₀ (λ e → o₀≢o₁ r (sym e)))
  u-r : u r ≡ T₀
  u-r = trans (cong₂ (λ p q → (p ⊗ u₀) ⊕ (q ⊗ u₁)) (δc-neq (o₀ r) r (o₀≢ r)) (δc-neq (o₁ r) r (o₁≢ r)))
              (cong₂ (λ p q → (p ⊕ q)) (⊗-zeroˡ u₀) (⊗-zeroˡ u₁))
  v-o₀ : v (o₀ c) ≡ v₀
  v-o₀ = δ-pick (o₀ c) (o₁ c) v₀ v₁ (o₀≢o₁ c)
  v-o₁ : v (o₁ c) ≡ v₁
  v-o₁ = trans (⊕-comm (δc (o₀ c) (o₁ c) ⊗ v₀) (δc (o₁ c) (o₁ c) ⊗ v₁))
              (δ-pick (o₁ c) (o₀ c) v₁ v₀ (λ e → o₀≢o₁ c (sym e)))
  v-c : v c ≡ T₀
  v-c = trans (cong₂ (λ p q → (p ⊗ v₀) ⊕ (q ⊗ v₁)) (δc-neq (o₀ c) c (o₀≢ c)) (δc-neq (o₁ c) c (o₁≢ c)))
              (cong₂ (λ p q → (p ⊕ q)) (⊗-zeroˡ v₀) (⊗-zeroˡ v₁))

  -- 嵌入的片在 i ≠ r、j ≠ c 处重现消元块（⊎ 当参数传进 go, 不用 with）
  emb-blk : ∀ i j → i ≢ r → j ≢ c → (u i ⊗ v j) ≡ blk i j
  emb-blk i j i≢r j≢c = go (≢→o i r i≢r) (≢→o j c j≢c)
    where
    go : (i ≡ o₀ r ⊎ i ≡ o₁ r) → (j ≡ o₀ c ⊎ j ≡ o₁ c) → (u i ⊗ v j) ≡ blk i j
    go (inj₁ refl) (inj₁ refl) = trans (cong₂ _⊗_ u-o₀ v-o₀) (sym e₁)
    go (inj₁ refl) (inj₂ refl) = trans (cong₂ _⊗_ u-o₀ v-o₁) (sym e₂)
    go (inj₂ refl) (inj₁ refl) = trans (cong₂ _⊗_ u-o₁ v-o₀) (sym e₃)
    go (inj₂ refl) (inj₂ refl) = trans (cong₂ _⊗_ u-o₁ v-o₁) (sym e₄)

  -- ④ 两片: (e_r + k) ⊗ row_r(A) 与 u ⊗ v
  ℓ₂ : Fin 2 → Fin 3 → Trit
  ℓ₂ fzero i = (δc r i) ⊕ (k i)
  ℓ₂ (fsuc fzero) i = u i
  rv₂ : Fin 2 → Fin 3 → Trit
  rv₂ fzero j = A r j
  rv₂ (fsuc fzero) j = v j

  -- 在主元行上: δ(r,r) + k_r = 1 + 0
  d : (δc r r) ⊕ (k r) ≡ T₁
  d = trans (cong (λ e → (e ⊕ (k r))) (δc-self r)) (cong (λ kk → T₁ ⊕ kk) k-r)

  -- 三个情形。右边的形状与 sumFin {2} 的展开逐层一致: 第一片 ⊕ (第二片 ⊕ T₀)
  -- 情形一 i = r: 第一片就是 row_r(A), 第二片是零
  case-r : ∀ j → (((δc r r) ⊕ (k r)) ⊗ (A r j)) ⊕ (((u r) ⊗ (v j)) ⊕ T₀) ≡ A r j
  case-r j =
    trans (cong (λ e → (((δc r r) ⊕ (k r)) ⊗ (A r j)) ⊕ e) (⊕-identityʳ ((u r) ⊗ (v j))))
          (trans (cong₂ (λ p q → (p ⊕ q))
                        (cong (λ e → (e ⊗ (A r j))) d)
                        (cong (λ e → (e ⊗ (v j))) u-r))
                 (trans (cong₂ (λ p q → (p ⊕ q)) (⊗-identityˡ (A r j)) (⊗-zeroˡ (v j)))
                        (⊕-identityʳ (A r j))))

  -- 情形二 i ≠ r、j = c: 第一片的 (i, c) 项是 (A(i,c)·a⁻¹)·a = A(i,c), 第二片是零
  case-r-c : ∀ i → i ≢ r → (((δc r i) ⊕ (k i)) ⊗ (A r c)) ⊕ (((u i) ⊗ (v c)) ⊕ T₀) ≡ A i c
  case-r-c i i≢r =
    trans (cong (λ e → (((δc r i) ⊕ (k i)) ⊗ (A r c)) ⊕ (((u i) ⊗ e) ⊕ T₀)) v-c)
    (trans (cong (λ e → (((δc r i) ⊕ (k i)) ⊗ (A r c)) ⊕ (e ⊕ T₀)) (⊗-zeroʳ (u i)))
           (trans (⊕-identityʳ _)
                  (trans (cong (λ e → ((e ⊕ (k i)) ⊗ (A r c))) (δc-neq r i (λ e → i≢r (sym e))))
                         (trans (cong (λ e → ((T₀ ⊕ e) ⊗ (A r c))) (k-o i i≢r))
                                (trans (TritSolver.solve 3 (λ x ia a → (x :* ia) :* a := a :* (x :* ia))
                                                      refl (A i c) (inv3 (A r c)) (A r c))
                                       (⊗-inv-cancel (A r c) (A i c) a≢0))))))

  -- 情形三 i ≠ r、j ≠ c: 第一片的 (i, j) 项是 k_i·A(r,j), 第二片是消元块 A(i,j) − k_i·A(r,j)
  case-ij : ∀ i j → i ≢ r → j ≢ c → (((δc r i) ⊕ (k i)) ⊗ (A r j)) ⊕ (((u i) ⊗ (v j)) ⊕ T₀) ≡ A i j
  case-ij i j i≢r j≢c =
    trans (cong (λ e → (((δc r i) ⊕ (k i)) ⊗ (A r j)) ⊕ (e ⊕ T₀)) (emb-blk i j i≢r j≢c))
           (trans (cong (λ e → ((e ⊕ (k i)) ⊗ (A r j)) ⊕ (blk i j ⊕ T₀)) (δc-neq r i (λ e → i≢r (sym e))))
                  (TritSolver.solve 3 (λ p q x → (p :* q) :+ ((x :+ :- (p :* q)) :+ conₜ T₀) := x)
                                    refl (k i) (A r j) (A i j)))

  isSum₂ : ∀ i j → A i j ≡ sumFin (λ w → ((ℓ₂ w i) ⊗ (rv₂ w j)))
  isSum₂ i j = go (dec⊎ (i ≟ r)) (dec⊎ (j ≟ c))
    where
    go : (i ≡ r ⊎ i ≢ r) → (j ≡ c ⊎ j ≢ c) → A i j ≡ sumFin (λ w → ((ℓ₂ w i) ⊗ (rv₂ w j)))
    go (inj₁ refl) _ = sym (case-r j)
    go (inj₂ i≢r) (inj₁ refl) = sym (case-r-c i i≢r)
    go (inj₂ i≢r) (inj₂ j≢c) = sym (case-ij i j i≢r j≢c)
