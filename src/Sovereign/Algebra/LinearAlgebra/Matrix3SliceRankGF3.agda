{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3
-- M39（F-T6d）: 切片的秩是矩阵秩的 3 倍 —— 切片分解的项数下界（2026-11-28 登记）。
--
-- 数学背景
--   M36 把首因子读成矩阵并取切片 SL A, 并证了 ★ SL-eval: SL A (a,b) (k′,k) = A k′ a·[b = k],
--   即 SL A = Aᵀ ⊗ I₃（9×9 的块对角阵 diag(Aᵀ, Aᵀ, Aᵀ)）。M38 的容量不等式需要「子空间里的非零矩阵
--   的切片至少多少个秩一项」。本件给出这个数: 若 SL A 是 m 个秩一项之和（M38 的 SliceSum A m）,
--   则 3·rk (rankF A) ≤ m（★★ SL-sum-rank）; 可逆矩阵至少 9 项（★★ SL-det≥9）。
--   证明分三步:
--     · ★ rows-le: SL A 是 m 个秩一项之和、且有 k 行（按 y 取的 z ↦ SL A y z）线性无关 ⟹ k ≤ m。
--       证法与 M38 的 ★ sub-le 同构: 取「第 t 项的系数在这 k 行上的值」Φ c t = Σₓ cₓ·sbₜ(yₓ); 两个系数向量的像相同
--       ⟹ 行组合相同（换序 + Fubini）⟹（行无关）系数相同; 于是 Φ 单射, 鸽笼给 k ≤ m。
--     · 行无关的见证, 三种情形: 单行看主元非零; 两行看一个非零的 2×2 子式（★ 消元 elim₂₀ / elim₂₁）;
--       三行看 det ≠ 0: 行相关（系数在某行非零）⟹ 该行是其余两行的组合 ⟹ A 是两片（row-dep→sum₂）⟹ det = 0。
--       见证由三步搜索 row-wit 给出, 与 M33 的 rankF 同形, 由 rk ≤ n 连接。
--     · ★ SL-rows: 切片的行 (a, b) 对应的是 A 的**列** a（Aᵀ 的行）, 所以见证取在 T₃ A 上:
--       行 (σₜ, b′) 在 (j, b) 处是 A j (σₜ)·δ(b′, b), 对 b′ 求和用 δ 挑出 b′ = b 的那一块。
--       转置不改变片数 / 行列式 / 交叉子式 / 秩（sumOf-ᵀ / det-ᵀ / xminor-ᵀ / rk-ᵀ）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 sumFin-comb、RowsIndep、★ rows-le;
--   · §2 RowIndep、sum₃ / sumFin-sum₃ / sum₃-split / sumFin-sum₂、⊕-absorb、⊕-zero→⊖₂、row₁、pair、
--     elim₂₀、elim₂₁、row₂-strip、row₂、σ₂、lam、ℓ₂、rv₂、row-dep-isSum、row-dep→sum₂、id₃、row₃;
--   · §3 T₃、sumOf-ᵀ、rk-ᵀ、det-ᵀ、xminor-ᵀ、SL-y、★ SL-rows、row₀、RowWit、★ row-wit、
--     ★★ SL-sum-rank、rk-3、★★ SL-det≥9。
--
-- 诚实边界
--   · 本件不改进任何下界数字: 它给 M38 的容量不等式提供 n（切片至少 3·rk 项）, 数字要等具体的子空间。
--   · 行无关见证说的是 Aᵀ 的行（= A 的列）。我最初把切片的行读成了 A 的行, 类型检查指出 A j (σₜ) 与 A (σₜ) j 对不上,
--     才改成取在 T₃ A 上 —— 这一处的方向由检查器把关, 不是我事先想清楚的。
--   · row-wit 与 M33 的 rankF 是两段平行的三步搜索, 不共享代码; 两者的秩由 rk ≤ n 连接, 不依赖 rankF 的内部结构。
--   · TritSolver 只证整系数环恒等式、不知道 3 = 0（TritStdlibRing 头注）。§2 的消元恒等式
--     d₀·Δ − E₁·y + E₂·b = 0、d₁·Δ + E₁·x − E₂·a = 0 只用交换律; 我最初写的带系数 2 的版本过不了 refl, 已改。
--
-- 复用（先查后写）: SL·SL-eval·⊗-zero-cancel·neg≡T₂⊗·⊕T₂(Matrix3HyperplaneGF3, M36) /
--   SliceSum·sb·sc·slice-eq·lin-dim(Matrix3SubspaceGF3, M38) / xminor·o₀·o₁(Matrix3CrossGF3, M30) /
--   Mat₃·det₃(Matrix3DetGF3, M29) / SumOf·sumOf-0·det-sumOf≤2(Matrix3SumOfGF3, M30) /
--   ⊖-zero→≡·⊗-invʳ·factor₁(Matrix3Factor2GF3, M31) / factor₂₃(Matrix3Factor23GF3, M32) /
--   RankF·rk·upper·lower·rankF·find₁·find₂·nz?·≢-no·col-decomp₃(Matrix3RankGF3, M33) /
--   inv3(GF3RowOps) / sumFin-scale(TensorRankAlgebraGF3) /
--   sumFin-scale₃·δc-sym·sumFin-swap₃(TensorRankFlattenGF3, M16) / sumFin-combine(TensorRankPowGF3, M16) /
--   sumFin-add(GF3RankNullity) / δc·sumFin-δ(GF3Dim) / sumFin·sumFin-cong(GF3LaplacianN) /
--   combine-surjective·remQuot·remQuot-combine(stdlib Data.Fin / Data.Fin.Properties) /
--   ⊕-identityˡ·⊕-identityʳ·⊗-zeroˡ·⊗-zeroʳ·⊗-comm·⊗-assoc(Base/Trit) / TritSolver(RingTheory/TritStdlibRing)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _*_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-antisym; ≮⇒≥; <⇒≤pred; *-monoʳ-≤)
open import Data.Fin using (Fin; combine; remQuot) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (combine-surjective; remQuot-combine)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊕-identityˡ; ⊕-identityʳ; ⊕-comm; ⊗-assoc; ⊗-comm;
  ⊗-identityˡ; ⊗-identityʳ; ⊗-zeroˡ; ⊗-zeroʳ; ⊗-distribʳ-⊕)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add)
open import Sovereign.Algebra.LinearAlgebra.GF3RowOps using (inv3)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (sumFin-scale₃; δc-sym; sumFin-swap₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-combine)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3CrossGF3 using (xminor; o₀; o₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3 using (SumOf; sumOf-0; det-sumOf≤2)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3 using (⊖-zero→≡; ⊗-invʳ; factor₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor23GF3 using (factor₂₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (RankF; rankF; find₁; find₂; nz?; ≢-no; col-decomp₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3
  using (SL; SL-eval; at₃; ⊗-zero-cancel; neg≡T₂⊗; ⊕T₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (SliceSum; sb; sc; slice-eq; lin-dim)

open SumOf using (ℓ; rv; isSum)
open RankF using (rk; upper; lower)

--------------------------------------------------------------------------------
-- §1 切片分解上的鸽笼: 线性无关的行数 ≤ 项数
--------------------------------------------------------------------------------

-- 和的线性组合: Σ (aᵢ ⊕ 2·bᵢ) ≡ Σa ⊕ 2·Σb
sumFin-comb : ∀ {n} (a b : Fin n → Trit) →
  sumFin (λ i → (a i) ⊕ (T₂ ⊗ (b i))) ≡ (sumFin a) ⊕ (T₂ ⊗ (sumFin b))
sumFin-comb a b =
  trans (sumFin-add (λ i → a i) (λ i → T₂ ⊗ (b i)))
        (cong (λ v → (sumFin a) ⊕ v) (sumFin-scale T₂ b))

-- A 的 k 个切片（行 yₓ ↦ z ↦ SL A yₓ z）线性无关: 在所有 z 处为零的组合是零组合
RowsIndep : (A : Mat₃) → (k : ℕ) → (Fin k → Pos 3) → Set
RowsIndep A k y = ∀ (c : Fin k → Trit) → (∀ z → sumFin (λ (x : Fin k) → (c x) ⊗ (SL A (y x) z)) ≡ T₀) →
                 ∀ (x : Fin k) → c x ≡ T₀

-- ★ 行数下界: SL A 是 m 个秩一项之和, 且有 k 行线性无关 ⟹ k ≤ m
rows-le : ∀ {A m k} (s : SliceSum A m) (y : Fin k → Pos 3) → RowsIndep A k y → k ≤ m
rows-le {A} {m} {k} s y ind = lin-dim Φ Φ-inj
  where
  -- 系数向量 ↦ 第 t 项的系数在这 k 行上的值
  Φ : (Fin k → Trit) → (Fin m → Trit)
  Φ c t = sumFin (λ x → (c x) ⊗ (sb s t (y x)))

  -- 换序: Σₓ cₓ·SL A (yₓ) z = Σₜ (Σₓ cₓ·sbₜ (yₓ))·scₜ z
  swap : ∀ (c : Fin k → Trit) (z : Out 3) → sumFin (λ x → (c x) ⊗ (SL A (y x) z)) ≡ sumFin (λ t → (Φ c t) ⊗ (sc s t z))
  swap c z =
    trans (sumFin-cong (λ x → cong (λ v → (c x) ⊗ v) (slice-eq s (y x) z)))
    (trans (sumFin-cong (λ x → sym (sumFin-scale₃ (c x) (λ t → sb s t (y x)) (λ t → sc s t z))))
    (trans (sumFin-cong (λ x → sumFin-cong (λ t → sym (⊗-assoc (c x) (sb s t (y x)) (sc s t z)))))
          (sym (sumFin-swap₃ k m (λ x t → (c x) ⊗ (sb s t (y x))) (λ t → sc s t z)))))

  -- Φ 线性
  Φ-lin : ∀ (c c' : Fin k → Trit) (t : Fin m) → Φ (λ x → (c x) ⊕ (T₂ ⊗ (c' x))) t ≡ (Φ c t) ⊕ (T₂ ⊗ (Φ c' t))
  Φ-lin c c' t =
    trans (sumFin-cong (λ x → TritSolver.solve 4 (λ p q r t → ((p :+ (t :* q)) :* r) := ((p :* r) :+ (t :* (q :* r))))
                                  refl (c x) (c' x) (sb s t (y x)) T₂))
          (sumFin-comb (λ x → (c x) ⊗ (sb s t (y x))) (λ x → (c' x) ⊗ (sb s t (y x))))

  -- 行组合对系数线性
  lin : ∀ (c c' : Fin k → Trit) (z : Out 3) → sumFin (λ x → ((c x) ⊕ (T₂ ⊗ (c' x))) ⊗ (SL A (y x) z)) ≡
                    (sumFin (λ x → (c x) ⊗ (SL A (y x) z))) ⊕ (T₂ ⊗ (sumFin (λ x → (c' x) ⊗ (SL A (y x) z))))
  lin c c' z =
    trans (sumFin-cong (λ x → TritSolver.solve 4 (λ p q r t → ((p :+ (t :* q)) :* r) := ((p :* r) :+ (t :* (q :* r))))
                                  refl (c x) (c' x) (SL A (y x) z) T₂))
          (sumFin-comb (λ x → (c x) ⊗ (SL A (y x) z)) (λ x → (c' x) ⊗ (SL A (y x) z)))

  -- 像相同 ⟹ 行组合相同
  eq : ∀ (c c' : Fin k → Trit) → (∀ t → Φ c t ≡ Φ c' t) → ∀ z →
       sumFin (λ x → (c x) ⊗ (SL A (y x) z)) ≡ sumFin (λ x → (c' x) ⊗ (SL A (y x) z))
  eq c c' e z =
    trans (swap c z)
    (trans (sumFin-cong (λ t → cong (λ v → v ⊗ (sc s t z)) (e t))) (sym (swap c' z)))

  -- 行组合的差分为零
  van : ∀ (c c' : Fin k → Trit) → (∀ t → Φ c t ≡ Φ c' t) → ∀ z →
        sumFin (λ x → ((c x) ⊕ (T₂ ⊗ (c' x))) ⊗ (SL A (y x) z)) ≡ T₀
  van c c' e z =
    trans (lin c c' z)
    (trans (cong (λ v → v ⊕ (T₂ ⊗ (sumFin (λ x → (c' x) ⊗ (SL A (y x) z))))) (eq c c' e z))
          (⊕T₂ (sumFin (λ x → (c' x) ⊗ (SL A (y x) z)))))

  -- Φ 单射: 行无关
  Φ-inj : ∀ (c c' : Fin k → Trit) → (∀ t → Φ c t ≡ Φ c' t) → ∀ x → c x ≡ c' x
  Φ-inj c c' e x =
    ⊖-zero→≡ (c x) (c' x)
      (trans (cong (λ v → (c x) ⊕ v) (neg≡T₂⊗ (c' x)))
             (ind (λ x → (c x) ⊕ (T₂ ⊗ (c' x))) (van c c' e) x))

--------------------------------------------------------------------------------
-- §2 A 的行无关见证
--------------------------------------------------------------------------------

-- A 的 n 行（σₜ ↦ A 的第 σₜ 行）线性无关: 在所有列上为零的组合是零组合
RowIndep : (A : Mat₃) → (n : ℕ) → (Fin n → Fin 3) → Set
RowIndep A n σ =
  ∀ (d : Fin n → Trit) → (∀ j → sumFin (λ t → (d t) ⊗ (A (σ t) j)) ≡ T₀) → ∀ (t : Fin n) → (d t) ≡ T₀

-- 三项和、二项和的显式读法（sumFin 在 Fin 3 / Fin 2 上展开, 去掉零尾）
sum₃ : (Fin 3 → Trit) → Trit
sum₃ f = (f fzero ⊕ (f (fsuc fzero) ⊕ f (fsuc (fsuc fzero))))

sumFin-sum₃ : ∀ (f : Fin 3 → Trit) → sumFin f ≡ sum₃ f
sumFin-sum₃ f = cong (λ v → (f fzero) ⊕ ((f (fsuc fzero)) ⊕ v)) (⊕-identityʳ (f (fsuc (fsuc fzero))))

-- 三项和按「i₀ + 其余两个」重排
sum₃-split : ∀ (i₀ : Fin 3) (f : Fin 3 → Trit) → (f i₀ ⊕ (f (o₀ i₀) ⊕ f (o₁ i₀))) ≡ sum₃ f
sum₃-split fzero f = refl
sum₃-split (fsuc fzero) f =
  TritSolver.solve 3 (λ p q r → q :+ (p :+ r) := p :+ (q :+ r)) refl (f fzero) (f (fsuc fzero)) (f (fsuc (fsuc fzero)))
sum₃-split (fsuc (fsuc fzero)) f =
  TritSolver.solve 3 (λ p q r → r :+ (p :+ q) := p :+ (q :+ r)) refl (f fzero) (f (fsuc fzero)) (f (fsuc (fsuc fzero)))

-- 二项和的读法（去掉零尾）
sumFin-sum₂ : ∀ (g : Fin 2 → Trit) → sumFin g ≡ (g fzero ⊕ g (fsuc fzero))
sumFin-sum₂ g = cong (λ v → (g fzero) ⊕ v) (⊕-identityʳ (g (fsuc fzero)))

-- 零项可以补进去
⊕-absorb : ∀ g z → z ≡ T₀ → g ≡ (g ⊕ z)
⊕-absorb g z e = trans (sym (⊕-identityʳ g)) (cong (λ v → g ⊕ v) (sym e))

-- 组合为零 ⟹ 首项是其余两项的 −1 倍
⊕-zero→⊖₂ : ∀ x y z → (x ⊕ (y ⊕ z)) ≡ T₀ → x ≡ (T₂ ⊗ y) ⊕ (T₂ ⊗ z)
⊕-zero→⊖₂ x y z e =

    (trans ((sym (⊕-identityʳ x)))
      (trans ((sym ((cong (λ v → x ⊕ v) (⊕T₂ (y ⊕ z))))))
        (trans (TritSolver.solve 4 (λ p q r t → p :+ ((q :+ r) :+ (t :* (q :+ r))) := (p :+ (q :+ r)) :+ (t :* (q :+ r))) refl x y z T₂)
          (trans ((cong (λ v → v ⊕ (T₂ ⊗ (y ⊕ z))) (e)))
            (trans (⊕-identityˡ (T₂ ⊗ (y ⊕ z))) (TritSolver.solve 3 (λ t q r → t :* (q :+ r) := (t :* q) :+ (t :* r)) refl T₂ y z))))))

-- 单行: 主元非零 ⟹ 这一行不是零向量
row₁ : ∀ (A : Mat₃) (r c : Fin 3) → (A r c ≢ T₀) → RowIndep A 1 (λ _ → r)
row₁ A r c piv d h fzero =
  ⊗-zero-cancel (A r c) (d fzero) piv
    (trans (⊗-comm (A r c) (d fzero)) (trans (sym (⊕-identityʳ ((d fzero) ⊗ (A r c)))) (h c)))

-- 两行的指标
pair : Fin 3 → Fin 3 → Fin 2 → Fin 3
pair r p fzero = r
pair r p (fsuc fzero) = p

-- 2×2 消元: d₀·a + d₁·b = 0 且 d₀·x + d₁·y = 0, 记 Δ = a·y − b·x。则 d₀·Δ = 0 且 d₁·Δ = 0。
--   记两个方程的左边为 E₁、E₂。d₀·Δ − E₁·y + E₂·b 与 d₁·Δ + E₁·x − E₂·a 是整系数环恒等式
--   （只用交换律: d₀·a·x = d₀·x·a）, 再用 ⊕-absorb 把为零的项补进去。
elim₂₀ : ∀ (d₀ d₁ a b x y : Trit) → ((d₀ ⊗ a) ⊕ (d₁ ⊗ b)) ≡ T₀ → ((d₀ ⊗ x) ⊕ (d₁ ⊗ y)) ≡ T₀ →
         (d₀ ⊗ ((a ⊗ y) ⊕ negate (b ⊗ x))) ≡ T₀
elim₂₀ d₀ d₁ a b x y e1 e2 =

    (trans (⊕-absorb (d₀ ⊗ ((a ⊗ y) ⊕ negate (b ⊗ x))) (negate (((d₀ ⊗ a) ⊕ (d₁ ⊗ b)) ⊗ y))
        (cong negate
          (trans
            (cong (λ v → v ⊗ y) e1) (⊗-zeroˡ y))))
      (trans (⊕-absorb ((d₀ ⊗ ((a ⊗ y) ⊕ negate (b ⊗ x))) ⊕ (negate (((d₀ ⊗ a) ⊕ (d₁ ⊗ b)) ⊗ y))) (((d₀ ⊗ x) ⊕ (d₁ ⊗ y)) ⊗ b)
          (trans
            (cong (λ v → v ⊗ b) e2) (⊗-zeroˡ b))) (TritSolver.solve 6 (λ v w p q r s → (v :* ((p :* s) :+ :- (q :* r))) :+ :- ((((v :* p) :+ (w :* q)) :* s)) :+ (((v :* r) :+ (w :* s)) :* q) := conₜ T₀) refl d₀ d₁ a b x y)))

elim₂₁ : ∀ (d₀ d₁ a b x y : Trit) → ((d₀ ⊗ a) ⊕ (d₁ ⊗ b)) ≡ T₀ → ((d₀ ⊗ x) ⊕ (d₁ ⊗ y)) ≡ T₀ →
         (d₁ ⊗ ((a ⊗ y) ⊕ negate (b ⊗ x))) ≡ T₀
elim₂₁ d₀ d₁ a b x y e1 e2 =

    (trans (⊕-absorb (d₁ ⊗ ((a ⊗ y) ⊕ negate (b ⊗ x))) (((d₀ ⊗ a) ⊕ (d₁ ⊗ b)) ⊗ x)
        (trans
          (cong (λ v → v ⊗ x) e1) (⊗-zeroˡ x)))
      (trans (⊕-absorb ((d₁ ⊗ ((a ⊗ y) ⊕ negate (b ⊗ x))) ⊕ (((d₀ ⊗ a) ⊕ (d₁ ⊗ b)) ⊗ x)) (negate (((d₀ ⊗ x) ⊕ (d₁ ⊗ y)) ⊗ a))
          (cong negate
            (trans
              (cong (λ v → v ⊗ a) e2) (⊗-zeroˡ a)))) (TritSolver.solve 6 (λ v w p q r s → (w :* ((p :* s) :+ :- (q :* r))) :+ (((v :* p) :+ (w :* q)) :* r) :+ :- (((v :* r) :+ (w :* s)) :* p) := conₜ T₀) refl d₀ d₁ a b x y)))

-- 两行的组合为零（去掉零尾）
row₂-strip : ∀ (A : Mat₃) (r p : Fin 3) (d : Fin 2 → Trit) → (∀ j → sumFin (λ t → (d t) ⊗ (A (pair r p t) j)) ≡ T₀) →
             ∀ j → ((d fzero ⊗ A r j) ⊕ (d (fsuc fzero) ⊗ A p j)) ≡ T₀
row₂-strip A r p d h j = trans (sym (sumFin-sum₂ (λ t → (d t) ⊗ (A (pair r p t) j)))) (h j)

-- 两行: 以 (r, c) 为主元、行 r p、列 c q 的交叉子式非零 ⟹ 行 r、p 线性无关
--   Δ = A(r,c)·A(p,q) − A(p,c)·A(r,q); 两个方程分别在列 c、列 q 上取
row₂ : ∀ (A : Mat₃) (r c p q : Fin 3) → (xminor A r c p q ≢ T₀) → RowIndep A 2 (pair r p)
row₂ A r c p q m≢0 d h t =
  ⊗-zero-cancel (xminor A r c p q) (d t) m≢0 (elim t (row₂-strip A r p d h c) (row₂-strip A r p d h q))
  where
  -- 系数 d₀ 的方程用 elim₂₀, d₁ 的用 elim₂₁（子式写在乘积的左边, 所以先交换）
  elim : (t : Fin 2) → ((d fzero ⊗ A r c) ⊕ (d (fsuc fzero) ⊗ A p c)) ≡ T₀ →
         ((d fzero ⊗ A r q) ⊕ (d (fsuc fzero) ⊗ A p q)) ≡ T₀ → ((xminor A r c p q) ⊗ (d t)) ≡ T₀
  elim fzero e1 e2 =
    trans (⊗-comm (xminor A r c p q) (d fzero))
          (elim₂₀ (d fzero) (d (fsuc fzero)) (A r c) (A p c) (A r q) (A p q) e1 e2)
  elim (fsuc fzero) e1 e2 =
    trans (⊗-comm (xminor A r c p q) (d (fsuc fzero)))
          (elim₂₁ (d fzero) (d (fsuc fzero)) (A r c) (A p c) (A r q) (A p q) e1 e2)

-- 行相关 ⟹ 两片。记号（i₀ 是系数非零的那一行, σ₂ i₀ = (o₀ i₀, o₁ i₀) 是其余两行）:
--   lam c i₀ i = 2·c(i₀)⁻¹·cᵢ 是消元系数; ℓ₂ 的第 k 片左向量是 e_{σₖ} + λ_{σₖ}·e_{i₀}; 右向量是 A 的第 σₖ 行
σ₂ : Fin 3 → Fin 2 → Fin 3
σ₂ i₀ fzero = o₀ i₀
σ₂ i₀ (fsuc fzero) = o₁ i₀

lam : (Fin 3 → Trit) → Fin 3 → Fin 3 → Trit
lam c i₀ i = T₂ ⊗ ((inv3 (c i₀)) ⊗ (c i))

ℓ₂ : (Fin 3 → Trit) → Fin 3 → Fin 2 → Fin 3 → Trit
ℓ₂ c i₀ k i' = (δc (σ₂ i₀ k) i') ⊕ ((lam c i₀ (σ₂ i₀ k)) ⊗ (δc i₀ i'))

rv₂ : Mat₃ → Fin 3 → Fin 2 → Fin 3 → Trit
rv₂ A i₀ k j = A (σ₂ i₀ k) j

-- 两片之和等于 A: 行 i₀ 处读出 hd, 其余两行处只剩自己那一片（δ 挑出一项, 另一片乘 0）
--   i₀ 与 i' 都要是模式变量（δ 才归约）, 所以单独做成函数, 不放在 where 里
row-dep-isSum : ∀ (A : Mat₃) (c : Fin 3 → Trit) (i₀ : Fin 3) →
  (∀ j → (A i₀ j) ≡ sumFin (λ k → ((lam c i₀ (σ₂ i₀ k)) ⊗ (A (σ₂ i₀ k) j)))) →
  ∀ i' j → (A i' j) ≡ sumFin (λ k → ((ℓ₂ c i₀ k i') ⊗ (rv₂ A i₀ k j)))
row-dep-isSum A c i₀ hd i' j with i₀ | i'
... | fzero | fzero =

  (trans (hd j)
    (trans (sumFin-sum₂ (λ k → ((lam c fzero (σ₂ fzero k)) ⊗ (A (σ₂ fzero k) j))))
      (trans (TritSolver.solve 4 (λ l₁ x l₂ y → ((l₁ :* x) :+ (l₂ :* y)) := (((conₜ T₀ :+ (l₁ :* conₜ T₁)) :* x) :+ ((conₜ T₀ :+ (l₂ :* conₜ T₁)) :* y))) refl (lam c fzero (σ₂ fzero fzero)) (A (σ₂ fzero fzero) j) (lam c fzero (σ₂ fzero (fsuc fzero))) (A (σ₂ fzero (fsuc fzero)) j)) ((sym (sumFin-sum₂ (λ k → ((ℓ₂ c fzero k fzero) ⊗ (rv₂ A fzero k j)))))))))
... | fzero | (fsuc fzero) =

  (trans ((sym (TritSolver.solve 4 (λ l₁ x l₂ y → (((conₜ T₁ :+ (l₁ :* conₜ T₀)) :* x) :+ ((conₜ T₀ :+ (l₂ :* conₜ T₀)) :* y)) := x) refl (lam c fzero (σ₂ fzero fzero)) (A (σ₂ fzero fzero) j) (lam c fzero (σ₂ fzero (fsuc fzero))) (A (σ₂ fzero (fsuc fzero)) j)))) ((sym (sumFin-sum₂ (λ k → ((ℓ₂ c fzero k (fsuc fzero)) ⊗ (rv₂ A fzero k j)))))))
... | fzero | (fsuc (fsuc fzero)) =

  (trans ((sym (TritSolver.solve 4 (λ l₁ x l₂ y → (((conₜ T₀ :+ (l₁ :* conₜ T₀)) :* x) :+ ((conₜ T₁ :+ (l₂ :* conₜ T₀)) :* y)) := y) refl (lam c fzero (σ₂ fzero fzero)) (A (σ₂ fzero fzero) j) (lam c fzero (σ₂ fzero (fsuc fzero))) (A (σ₂ fzero (fsuc fzero)) j)))) ((sym (sumFin-sum₂ (λ k → ((ℓ₂ c fzero k (fsuc (fsuc fzero))) ⊗ (rv₂ A fzero k j)))))))
... | (fsuc fzero) | fzero =

  (trans ((sym (TritSolver.solve 4 (λ l₁ x l₂ y → (((conₜ T₁ :+ (l₁ :* conₜ T₀)) :* x) :+ ((conₜ T₀ :+ (l₂ :* conₜ T₀)) :* y)) := x) refl (lam c (fsuc fzero) (σ₂ (fsuc fzero) fzero)) (A (σ₂ (fsuc fzero) fzero) j) (lam c (fsuc fzero) (σ₂ (fsuc fzero) (fsuc fzero))) (A (σ₂ (fsuc fzero) (fsuc fzero)) j)))) ((sym (sumFin-sum₂ (λ k → ((ℓ₂ c (fsuc fzero) k fzero) ⊗ (rv₂ A (fsuc fzero) k j)))))))
... | (fsuc fzero) | (fsuc fzero) =

  (trans (hd j)
    (trans (sumFin-sum₂ (λ k → ((lam c (fsuc fzero) (σ₂ (fsuc fzero) k)) ⊗ (A (σ₂ (fsuc fzero) k) j))))
      (trans (TritSolver.solve 4 (λ l₁ x l₂ y → ((l₁ :* x) :+ (l₂ :* y)) := (((conₜ T₀ :+ (l₁ :* conₜ T₁)) :* x) :+ ((conₜ T₀ :+ (l₂ :* conₜ T₁)) :* y))) refl (lam c (fsuc fzero) (σ₂ (fsuc fzero) fzero)) (A (σ₂ (fsuc fzero) fzero) j) (lam c (fsuc fzero) (σ₂ (fsuc fzero) (fsuc fzero))) (A (σ₂ (fsuc fzero) (fsuc fzero)) j)) ((sym (sumFin-sum₂ (λ k → ((ℓ₂ c (fsuc fzero) k (fsuc fzero)) ⊗ (rv₂ A (fsuc fzero) k j)))))))))
... | (fsuc fzero) | (fsuc (fsuc fzero)) =

  (trans ((sym (TritSolver.solve 4 (λ l₁ x l₂ y → (((conₜ T₀ :+ (l₁ :* conₜ T₀)) :* x) :+ ((conₜ T₁ :+ (l₂ :* conₜ T₀)) :* y)) := y) refl (lam c (fsuc fzero) (σ₂ (fsuc fzero) fzero)) (A (σ₂ (fsuc fzero) fzero) j) (lam c (fsuc fzero) (σ₂ (fsuc fzero) (fsuc fzero))) (A (σ₂ (fsuc fzero) (fsuc fzero)) j)))) ((sym (sumFin-sum₂ (λ k → ((ℓ₂ c (fsuc fzero) k (fsuc (fsuc fzero))) ⊗ (rv₂ A (fsuc fzero) k j)))))))
... | (fsuc (fsuc fzero)) | fzero =

  (trans ((sym (TritSolver.solve 4 (λ l₁ x l₂ y → (((conₜ T₁ :+ (l₁ :* conₜ T₀)) :* x) :+ ((conₜ T₀ :+ (l₂ :* conₜ T₀)) :* y)) := x) refl (lam c (fsuc (fsuc fzero)) (σ₂ (fsuc (fsuc fzero)) fzero)) (A (σ₂ (fsuc (fsuc fzero)) fzero) j) (lam c (fsuc (fsuc fzero)) (σ₂ (fsuc (fsuc fzero)) (fsuc fzero))) (A (σ₂ (fsuc (fsuc fzero)) (fsuc fzero)) j)))) ((sym (sumFin-sum₂ (λ k → ((ℓ₂ c (fsuc (fsuc fzero)) k fzero) ⊗ (rv₂ A (fsuc (fsuc fzero)) k j)))))))
... | (fsuc (fsuc fzero)) | (fsuc fzero) =

  (trans ((sym (TritSolver.solve 4 (λ l₁ x l₂ y → (((conₜ T₀ :+ (l₁ :* conₜ T₀)) :* x) :+ ((conₜ T₁ :+ (l₂ :* conₜ T₀)) :* y)) := y) refl (lam c (fsuc (fsuc fzero)) (σ₂ (fsuc (fsuc fzero)) fzero)) (A (σ₂ (fsuc (fsuc fzero)) fzero) j) (lam c (fsuc (fsuc fzero)) (σ₂ (fsuc (fsuc fzero)) (fsuc fzero))) (A (σ₂ (fsuc (fsuc fzero)) (fsuc fzero)) j)))) ((sym (sumFin-sum₂ (λ k → ((ℓ₂ c (fsuc (fsuc fzero)) k (fsuc fzero)) ⊗ (rv₂ A (fsuc (fsuc fzero)) k j)))))))
... | (fsuc (fsuc fzero)) | (fsuc (fsuc fzero)) =

  (trans (hd j)
    (trans (sumFin-sum₂ (λ k → ((lam c (fsuc (fsuc fzero)) (σ₂ (fsuc (fsuc fzero)) k)) ⊗ (A (σ₂ (fsuc (fsuc fzero)) k) j))))
      (trans (TritSolver.solve 4 (λ l₁ x l₂ y → ((l₁ :* x) :+ (l₂ :* y)) := (((conₜ T₀ :+ (l₁ :* conₜ T₁)) :* x) :+ ((conₜ T₀ :+ (l₂ :* conₜ T₁)) :* y))) refl (lam c (fsuc (fsuc fzero)) (σ₂ (fsuc (fsuc fzero)) fzero)) (A (σ₂ (fsuc (fsuc fzero)) fzero) j) (lam c (fsuc (fsuc fzero)) (σ₂ (fsuc (fsuc fzero)) (fsuc fzero))) (A (σ₂ (fsuc (fsuc fzero)) (fsuc fzero)) j)) ((sym (sumFin-sum₂ (λ k → ((ℓ₂ c (fsuc (fsuc fzero)) k (fsuc (fsuc fzero))) ⊗ (rv₂ A (fsuc (fsuc fzero)) k j)))))))))

-- 行相关 ⟹ 两片: 三行的组合为零、系数在 i₀ 处非零 ⟹ 第 i₀ 行是其余两行的组合（乘 c(i₀)⁻¹ 之后）
row-dep→sum₂ : ∀ (A : Mat₃) (c : Fin 3 → Trit) (i₀ : Fin 3) →
  (∀ j → sumFin (λ i → (c i) ⊗ (A i j)) ≡ T₀) → (c i₀ ≢ T₀) → SumOf 2 A
row-dep→sum₂ A c i₀ h piv = record { ℓ = ℓ₂ c i₀ ; rv = rv₂ A i₀ ; isSum = row-dep-isSum A c i₀ hd }
  where
  -- 三项和按 i₀ 拆开
  strip : ∀ j → ((c i₀ ⊗ A i₀ j) ⊕ ((c (o₀ i₀) ⊗ A (o₀ i₀) j) ⊕ (c (o₁ i₀) ⊗ A (o₁ i₀) j))) ≡
               sumFin (λ i → (c i) ⊗ (A i j))
  strip j = trans (sum₃-split i₀ (λ i → (c i) ⊗ (A i j))) (sym (sumFin-sum₃ (λ i → (c i) ⊗ (A i j))))
  -- 两片之和（左向量已乘 c(i₀)⁻¹）为零
  mul : ∀ j → ((((inv3 (c i₀)) ⊗ (c i₀)) ⊗ (A i₀ j)) ⊕ ((((inv3 (c i₀)) ⊗ (c (o₀ i₀))) ⊗ (A (o₀ i₀) j)) ⊕ (((inv3 (c i₀)) ⊗ (c (o₁ i₀))) ⊗ (A (o₁ i₀) j)))) ≡ T₀
  mul j =

    (trans (TritSolver.solve 7 (λ v p x q y r z → ((v :* p) :* x) :+ (((v :* q) :* y) :+ ((v :* r) :* z)) := v :* ((p :* x) :+ ((q :* y) :+ (r :* z)))) refl (inv3 (c i₀)) (c i₀) (A i₀ j) (c (o₀ i₀)) (A (o₀ i₀) j) (c (o₁ i₀)) (A (o₁ i₀) j))
      (trans ((cong (λ v → (inv3 (c i₀)) ⊗ v) (strip j)))
        (trans ((cong (λ v → (inv3 (c i₀)) ⊗ v) (h j))) (⊗-zeroʳ (inv3 (c i₀))))))
  -- 首片在乘以 c(i₀)⁻¹ 之后就是 A 的第 i₀ 行
  stepA : ∀ j → (((inv3 (c i₀)) ⊗ (c i₀)) ⊗ (A i₀ j)) ≡ (A i₀ j)
  stepA j =

    (trans ((cong (λ v → v ⊗ (A i₀ j))
          (trans (⊗-comm (inv3 (c i₀)) (c i₀)) (⊗-invʳ (c i₀) piv)))) (⊗-identityˡ (A i₀ j)))
  -- A 的第 i₀ 行与其余两行（乘过 c(i₀)⁻¹）的组合为零
  e : ∀ j → ((A i₀ j) ⊕ ((((inv3 (c i₀)) ⊗ (c (o₀ i₀))) ⊗ (A (o₀ i₀) j)) ⊕ (((inv3 (c i₀)) ⊗ (c (o₁ i₀))) ⊗ (A (o₁ i₀) j)))) ≡ T₀
  e j =

    (trans ((cong (λ v → v ⊕ ((((inv3 (c i₀)) ⊗ (c (o₀ i₀))) ⊗ (A (o₀ i₀) j)) ⊕ (((inv3 (c i₀)) ⊗ (c (o₁ i₀))) ⊗ (A (o₁ i₀) j)))) ((sym (stepA j))))) (mul j))
  -- 第 i₀ 行是其余两行的组合
  hd : ∀ j → (A i₀ j) ≡ sumFin (λ k → (lam c i₀ (σ₂ i₀ k)) ⊗ (A (σ₂ i₀ k) j))
  hd j =

    (trans (⊕-zero→⊖₂ (A i₀ j) (((inv3 (c i₀)) ⊗ (c (o₀ i₀))) ⊗ (A (o₀ i₀) j)) (((inv3 (c i₀)) ⊗ (c (o₁ i₀))) ⊗ (A (o₁ i₀) j)) (e j))
      (trans ((cong (λ v → v ⊕ (T₂ ⊗ (((inv3 (c i₀)) ⊗ (c (o₁ i₀))) ⊗ (A (o₁ i₀) j)))) ((sym (⊗-assoc T₂ ((inv3 (c i₀)) ⊗ (c (o₀ i₀))) (A (o₀ i₀) j))))))
        (trans ((cong (λ v → ((lam c i₀ (o₀ i₀)) ⊗ (A (o₀ i₀) j)) ⊕ v) ((sym (⊗-assoc T₂ ((inv3 (c i₀)) ⊗ (c (o₁ i₀))) (A (o₁ i₀) j)))))) (TritSolver.solve 2 (λ p q → p :+ q := p :+ (q :+ conₜ T₀)) refl ((lam c i₀ (o₀ i₀)) ⊗ (A (o₀ i₀) j)) ((lam c i₀ (o₁ i₀)) ⊗ (A (o₁ i₀) j))))))

-- 三行的指标
id₃ : Fin 3 → Fin 3
id₃ i = i

-- 三行: det ≠ 0。行相关时系数有一个非零（find₁）, 于是两片（row-dep→sum₂）, 于是 det = 0。
row₃ : ∀ (A : Mat₃) → (det₃ A ≢ T₀) → RowIndep A 3 id₃
row₃ A d c h t with find₁ c
... | inj₂ z = z t
... | inj₁ (i₀ , piv) = ⊥-elim (d (det-sumOf≤2 ≤-refl (row-dep→sum₂ A c i₀ h piv)))

--------------------------------------------------------------------------------
-- §3 转置、嵌入与主定理
--------------------------------------------------------------------------------

-- 转置。切片的行 (a, b) 在 (k′, k) 处是 A k′ a·δ(b, k)（M36 的 ★ SL-eval）: 固定 k, (a, k′) ↦ A k′ a 是 Aᵀ。
--   所以 SL A 的行对应的是 A 的列, §2 的行无关要用在 T₃ A 上。下面四条说转置不改变片数、行列式、子式与秩。
T₃ : Mat₃ → Mat₃
T₃ A i j = A j i

-- 秩一片在转置下左右向量互换
sumOf-ᵀ : ∀ {k} {A : Mat₃} → SumOf k A → SumOf k (T₃ A)
sumOf-ᵀ {k} {A} s = record { ℓ = rv s ; rv = ℓ s ; isSum = isSumᵀ }
  where
  isSumᵀ : ∀ i j → (T₃ A) i j ≡ sumFin (λ u → ((rv s u i) ⊗ (ℓ s u j)))
  isSumᵀ i j = trans (isSum s j i) (sumFin-cong (λ u → ⊗-comm (ℓ s u j) (rv s u i)))

-- 秩在转置下不变（两个方向都用 RankF.lower）
rk-ᵀ : ∀ (A : Mat₃) → (rk (rankF (T₃ A))) ≡ (rk (rankF A))
rk-ᵀ A =
  ≤-antisym (lower (rankF (T₃ A)) (rk (rankF A)) (sumOf-ᵀ (upper (rankF A))))
            (lower (rankF A) (rk (rankF (T₃ A))) (sumOf-ᵀ (upper (rankF (T₃ A)))))

-- 行列式在转置下不变（九元多项式恒等式, 整条交给 TritSolver）
det-ᵀ : ∀ (A : Mat₃) → (det₃ (T₃ A)) ≡ (det₃ A)
det-ᵀ A =
  TritSolver.solve 9
    (λ a b c d e f g h i →
     ((((a :* e) :* i) :+ ((d :* h) :* c)) :+ ((g :* b) :* f)) :+
     :- ((((g :* e) :* c) :+ ((d :* b) :* i)) :+ ((a :* h) :* f))
     :=
     ((((a :* e) :* i) :+ ((b :* f) :* g)) :+ ((c :* d) :* h)) :+
     :- ((((c :* e) :* g) :+ ((b :* d) :* i)) :+ ((a :* f) :* h)))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero)))
    (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero)))
    (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 交叉子式在转置下: 主元 (r, c)、块 (p, q) 变成主元 (c, r)、块 (q, p)（第二个乘积的因子次序交换, 交给 TritSolver）
xminor-ᵀ : ∀ (A : Mat₃) (r c p q : Fin 3) → (xminor (T₃ A) r c p q) ≡ (xminor A c r q p)
xminor-ᵀ A r c p q =
  TritSolver.solve 4 (λ a b u v → (a :* b) :+ :- (u :* v) := (a :* b) :+ :- (v :* u))
    refl (A c r) (A q p) (A c p) (A q r)

-- 把 A 的 n 个行指标嵌进 SL A 的行指标: 序号 x ↔ (b, t) = remQuot n x, 行取 (σ t, b)
SL-y : (n : ℕ) → (Fin n → Fin 3) → Fin (3 * n) → Pos 3
SL-y n σ x = (σ (proj₂ (remQuot {3} n x)) , proj₁ (remQuot {3} n x))

-- ★ 行族嵌入: Aᵀ 的行 σ（= A 的列 σ）线性无关 ⟹ SL A 的行 (σₜ, b)（共 3n 个）线性无关
--   行 (σₜ, b′) 在 (j, b) 处是 A j (σₜ)·δ(b′, b); 对 b′ 求和用 δ 挑出 b′ = b 的那一块
SL-rows : ∀ (A : Mat₃) (n : ℕ) (σ : Fin n → Fin 3) → RowIndep (T₃ A) n σ → RowsIndep A (3 * n) (SL-y n σ)
SL-rows A n σ ind d h x with combine-surjective {3} {n} x
... | b , t , hij = trans (cong d (sym hij)) (ind (λ t' → (d (combine b t'))) (col b) t)
  where
  -- 换序: 对序号求和, 先按 b′ 分块; 块 b′ 在 (j, b) 处乘 δ(b′, b)
  swap-col : ∀ b j → sumFin (λ x → ((d x) ⊗ (SL A (SL-y n σ x) (j , b)))) ≡
                       sumFin (λ t' → ((d (combine b t')) ⊗ (A j (σ t'))))
  swap-col b j =

    (trans (sumFin-combine 3 n (λ x → ((d x) ⊗ (SL A (SL-y n σ x) (j , b)))))
      (trans (sumFin-cong (λ b′ → sumFin-cong (λ t → cong (λ v → ((d (combine b′ t)) ⊗ v))
              (cong (λ v → (SL A ((σ (proj₂ v)) , (proj₁ v)) (j , b))) (remQuot-combine b′ t)))))
        (trans (sumFin-cong (λ b′ → sumFin-cong (λ t → cong (λ v → ((d (combine b′ t)) ⊗ v)) (SL-eval A (σ t) b′ j b))))
          (trans (sumFin-cong (λ b′ → sumFin-cong (λ t → TritSolver.solve 3 (λ p q r → p :* (q :* r) := r :* (p :* q)) refl (d (combine b′ t)) (A j (σ t)) (δc b′ b))))
            (trans (sumFin-cong (λ b′ → sumFin-scale₃ (δc b′ b) (λ t → (d (combine b′ t))) (λ t → (A j (σ t)))))
              (trans (sumFin-cong (λ b′ → ⊗-comm (δc b′ b) (sumFin (λ t → ((d (combine b′ t)) ⊗ (A j (σ t)))))))
                (trans (sumFin-swap₃ n 3 (λ t b′ → ((d (combine b′ t)) ⊗ (A j (σ t)))) (λ b′ → (δc b′ b))) (sumFin-cong (λ t → trans (sumFin-cong (λ b′ → ⊗-comm ((d (combine b′ t)) ⊗ (A j (σ t))) (δc b′ b)))
                      (trans (sumFin-cong (λ b′ → cong (λ v → v ⊗ ((d (combine b′ t)) ⊗ (A j (σ t)))) (δc-sym b′ b))) (sumFin-δ (λ b′ → ((d (combine b′ t)) ⊗ (A j (σ t)))) b)))))))))))
  col : ∀ b j → sumFin (λ t' → ((d (combine b t')) ⊗ (A j (σ t')))) ≡ T₀
  col b j = trans (sym (swap-col b j)) (h (j , b))

-- 零行族
row₀ : ∀ (A : Mat₃) → RowIndep A zero (λ ())
row₀ A d h ()

-- 行无关见证的记录: n 个无关的行指标, 且秩不超过 n
record RowWit (A : Mat₃) : Set where
  field
    n    : ℕ
    σ    : Fin n → Fin 3
    indep : RowIndep A n σ
    rk≤  : (rk (rankF A)) ≤ n
open RowWit using (n; σ; indep; rk≤) public

-- ★ 见证的搜索（三步, 与 M33 的 rankF 同形）: det ≠ 0 取全部三行; 否则找主元,
--   交叉子式全零取主元所在的一行, 有非零交叉子式取 (主元行, 子式行)。
--   每一步带一个 SumOf n A, 用 RankF.lower 得 rk ≤ n。用在 T₃ A 上就得到 A 的列无关见证。
row-wit : ∀ (A : Mat₃) → RowWit A
row-wit A with nz? (det₃ A)
... | yes d = record { n = 3 ; σ = id₃ ; indep = row₃ A d ; rk≤ = lower (rankF A) 3 (col-decomp₃ A) }
... | no nd = go-nz (find₂ A)
  where
  det₀ : det₃ A ≡ T₀
  det₀ = ≢-no (det₃ A) nd
  go-nz : (Σ (Fin 3 × Fin 3) (λ (i , j) → A i j ≢ T₀)) ⊎ (∀ i j → A i j ≡ T₀) → RowWit A
  go-nz (inj₂ z) = record { n = zero ; σ = λ () ; indep = row₀ A ; rk≤ = lower (rankF A) zero (sumOf-0 z) }
  go-nz (inj₁ ((r , c) , a≢0)) = go-x (find₂ (λ p q → xminor A r c p q))
    where
    go-x : (Σ (Fin 3 × Fin 3) (λ (p , q) → xminor A r c p q ≢ T₀)) ⊎ (∀ p q → xminor A r c p q ≡ T₀) → RowWit A
    go-x (inj₂ hz) =
      record { n = 1 ; σ = (λ _ → r) ; indep = row₁ A r c a≢0 ; rk≤ = lower (rankF A) 1 (factor₁ A r c a≢0 hz) }
    go-x (inj₁ ((p , q) , m≢0)) =
      record { n = 2 ; σ = (pair r p) ; indep = row₂ A r c p q m≢0 ; rk≤ = lower (rankF A) 2 (factor₂₃ A r c a≢0 det₀) }

-- ★★ 切片分解的项数 ≥ 3·rk: SL A = Σ_{t<m} sbₜ ⊗ scₜ ⟹ 3·rk (rankF A) ≤ m
--   （SL A 是块对角阵 diag(Aᵀ, Aᵀ, Aᵀ), 秩 = 3·rk(A); 这里是它的「秩一项分解」版本）
SL-sum-rank : ∀ {A m} (s : SliceSum A m) → (3 * (rk (rankF A))) ≤ m
SL-sum-rank {A} {m} s =
  ≤-trans (subst (λ v → (3 * v) ≤ (3 * (n w))) (rk-ᵀ A) (*-monoʳ-≤ 3 (rk≤ w)))
          (rows-le s (SL-y (n w) (σ w)) (SL-rows A (n w) (σ w) (indep w)))
  where
  -- Aᵀ 的行无关见证（= A 的列无关见证）
  w : RowWit (T₃ A)
  w = row-wit (T₃ A)

-- det ≠ 0 ⟹ 秩恰为 3（上界: 列分解; 下界: 少于三片拼不出）
rk-3 : ∀ (A : Mat₃) → (det₃ A ≢ T₀) → (rk (rankF A)) ≡ 3
rk-3 A d =
  ≤-antisym (lower (rankF A) 3 (col-decomp₃ A))
            (≮⇒≥ (λ lt → d (det-sumOf≤2 (<⇒≤pred lt) (upper (rankF A)))))

-- ★★ 秩 3 的读法: 可逆矩阵的切片至少 9 个秩一项（M36 的「非零至少 3」在可逆情形下的三倍）
SL-det≥9 : ∀ {A m} (s : SliceSum A m) → (det₃ A ≢ T₀) → 9 ≤ m
SL-det≥9 {A} {m} s d = subst (λ v → (3 * v) ≤ m) (rk-3 A d) (SL-sum-rank s)
