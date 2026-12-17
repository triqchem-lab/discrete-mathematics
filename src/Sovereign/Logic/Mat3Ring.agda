{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- 3×3 矩阵环 M₃(F₃)：乘法 mm₃ 的结合律、单位律，伴随矩阵给出的逆恒等式，以及「有逆 ⟺ 行列式不为零」。
-- 为「808,704 的双重计数进内核」这条路线补的第一块（代数层）；数值一律由内核全枚举，不手打。
--
-- 数学背景：M₃(F₃) = Mat₃（Matrix3DetGF3，按行列查表的函数），乘法是 TensorRankTransportGF3 的 mm₃：
--     mm₃ X Y i j = Σ_k (X i k) ⊗ (Y k j)
--   结合律是四次改写（和号内提右因子 → 换求和次序 → 逐点 ⊗-assoc → 和号内提左因子），全是库里的求和引理；
--   单位元是 I₃ = δc（Kronecker δ），用 sumFin-single 取和号里唯一的一项。
--   伴随矩阵 adj₃ M 的 (i, j) 元是删去第 j 行、第 i 列的带符号余子式 cof₃ M j i；
--   对全部 3⁹ = 19,683 个矩阵，内核算出 M · adj₃ M = (det₃ M) · I₃ = adj₃ M · M；
--   一般的 M 逐位等于 mk-of M（它的九个元按 mk 的次序装回去），所以恒等式对一切 M 成立。
--
-- 本件证明的（都是内核定理；没有列出的说法不在本件里）：
--   ★ mm₃-assoc      ：(A·B)·C 与 A·(B·C) 逐位相等
--   ★ mm₃-identityˡ/ʳ：I₃·A 与 A、A·I₃ 与 A 逐位相等
--   ★ mm₃-adjʳ/ˡ     ：M·adj₃ M、adj₃ M·M 都逐位等于 (det₃ M) ⊗ I₃
--   ★★ left-inv→det≠0 ：有左逆的矩阵行列式不为零（全枚举「det = 0 ⇒ 有非零核向量」，左逆推出在向量上单射）
--   ★★ det≠0→inv      ：行列式不为零的矩阵有双边的逆，逆 = (det₃ M)⁻¹ · adj₃ M（minv）
--   ★★ mm₃-det-closed ：两个行列式不为零的矩阵，乘积的行列式也不为零；det-minv≠0：逆的行列式也不为零
--   [行列式不为零的矩阵在 mm₃ 下封闭、结合、有单位元 I₃（det₃ I₃ ≡ T₁）、逆仍在其中——这一句是上面各条与
--    §1 的组合，没有打包成一个群实例。]
--
-- 成本读数（2026-12-16，依赖的接口文件已在 _build/ 里）：结合律与单位律是纯符号推演，各 3 秒（即依赖加载）；
--   对全部 19,683 个矩阵各算一次乘积再比较约 5 秒（探针 kernel-eval/MmAssoc、MmUnit、MmEnumCost）。
--   整份编译 17 秒（含三次 3⁹ 全枚举：两个伴随恒等式、一个核向量搜索；核向量的候选先放伴随矩阵的列，只为省时间，枚举自己兜底）。
--
-- 复用（先查后写）：mm₃（TensorRankTransportGF3）；Mat₃ / det₃ / det₃-ext / minor₂ / minor₂-ext / I₃（Matrix3DetGF3）；
--   sumFin / sumFin-cong（GF3LaplacianN）；sumFin-single（GF3Barrier）；sumFin-scaleʳ / sumFin-swap-plain（TensorRankBudgetGF3）；
--   sumFin-scale（TensorRankAlgebraGF3）；⊗-assoc / ⊗-identityˡ / ⊗-identityʳ / ⊗-zeroˡ / ⊗-zeroʳ / negate（Base/Trit）；
--   mk（OrbitCount27）；decBoolEq / isYes-holds（Relation27）；mat≡ᵇ / decAllTrit⁹（F27Copies）；
--   mat≡ᵇ-true / ≡→≡ₜᵇ（F27Span；≡→≡ₜᵇ 原先在本件里重写过一份，2026-12-16 改为复用）；
--   mm₃-cong（F27MulLin）。库里没有、本件新写的：余子式表 cof₃、伴随矩阵 adj₃ 与它的外延性 adj₃-ext、
--   装回 mk 的 mk-of 与逐位 η（mk-η）、纯量阵 scaleI；§3–§6 新写的：向量上的作用 mv / mvt（把向量铺成三列相同的
--   矩阵后取第 0 列，混合结合律就是 mm₃-assoc 取一个元素）、核向量的判定 ker? 与候选表 cands、Trit 的乘法逆 trit-inv、
--   矩阵的逆 minv。库里 Analytic/DiscreteDE、Application/LeibnizT6、Application/HomologyHarmonic 各有一条同样陈述的
--   triple-≡（三个分量相等 ⇒ 三元组相等）；它们在别的层、带着不相关的依赖，这里没有 import，写了一条两行的 trip₃-≡。
--   内容上属于 Algebra/LinearAlgebra；放在 Logic 是为了复用 F27MulLin 的合同律、让 F₂₇ 这一支自足（与 F27MulLin 同样的处理）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Mat3Ring where

open import Data.Bool using (Bool; true; false; not; _∧_; T)
open import Data.Bool.ListAction using (any)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable.Core using (_→?_)
open import Data.List using (List; _∷_)
open import Data.List.Relation.Unary.Any.Properties using (any⁻)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; cong₂)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_; _⊕_; negate; ⊗-assoc; ⊗-identityˡ; ⊗-identityʳ; ⊗-zeroˡ; ⊗-zeroʳ)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; det₃-ext; minor₂; minor₂-ext; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.GF3Barrier using (sumFin-single)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBudgetGF3 using (sumFin-scaleʳ; sumFin-swap-plain)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.F27Copies using (Trip3; all-trip; _≡ₜᵇ_; mat≡ᵇ; decAllTrit⁹)
open import Sovereign.Logic.F27Span
  using (mat≡ᵇ-true; ≡ₜᵇ-true; T→≡true; ≡true→T; any-witness; ≡→≡ₜᵇ)
open import Sovereign.Logic.TransTable27 using (bool-false-true)
open import Sovereign.Logic.F27MulLin using (mm₃-cong; mm₃-scaleˡ; mm₃-scaleʳ)

--------------------------------------------------------------------------------
-- 1. 结合律与单位律（逐位；纯符号推演）
--------------------------------------------------------------------------------

-- 结合律。左边 Σ_k (Σ_j A p j ⊗ B j k) ⊗ C k q，四步改写成右边 Σ_j A p j ⊗ Σ_k (B j k ⊗ C k q)
mm₃-assoc : ∀ A B C p q → mm₃ (mm₃ A B) C p q ≡ mm₃ A (mm₃ B C) p q
mm₃-assoc A B C p q = trans s1 (trans s2 (trans s3 s4))
  where
  -- 和号内提右因子：Σ_k (Σ_j …) ⊗ c = Σ_k Σ_j (… ⊗ c)
  s1 : sumFin (λ k → sumFin (λ j → (A p j) ⊗ (B j k)) ⊗ (C k q)) ≡
       sumFin (λ k → sumFin (λ j → ((A p j) ⊗ (B j k)) ⊗ (C k q)))
  s1 = sumFin-cong (λ k → sym (sumFin-scaleʳ (λ j → (A p j) ⊗ (B j k)) (C k q)))

  -- 换求和次序
  s2 : sumFin (λ k → sumFin (λ j → ((A p j) ⊗ (B j k)) ⊗ (C k q))) ≡
       sumFin (λ j → sumFin (λ k → ((A p j) ⊗ (B j k)) ⊗ (C k q)))
  s2 = sumFin-swap-plain 3 3 (λ j k → ((A p j) ⊗ (B j k)) ⊗ (C k q))

  -- 逐点结合
  s3 : sumFin (λ j → sumFin (λ k → ((A p j) ⊗ (B j k)) ⊗ (C k q))) ≡
       sumFin (λ j → sumFin (λ k → (A p j) ⊗ ((B j k) ⊗ (C k q))))
  s3 = sumFin-cong (λ j → sumFin-cong (λ k → ⊗-assoc (A p j) (B j k) (C k q)))

  -- 和号内提左因子（sumFin-scale 自己的方向就是「展开形 → 提因子形」）
  s4 : sumFin (λ j → sumFin (λ k → (A p j) ⊗ ((B j k) ⊗ (C k q)))) ≡
       sumFin (λ j → (A p j) ⊗ sumFin (λ k → (B j k) ⊗ (C k q)))
  s4 = sumFin-cong (λ j → sumFin-scale (A p j) (λ k → (B j k) ⊗ (C k q)))

-- 左单位：I₃ 的第 p 行只在 (p , p) 上是 T₁
mm₃-identityˡ : ∀ A p q → mm₃ I₃ A p q ≡ A p q
mm₃-identityˡ A fzero q =
  sumFin-single fzero (λ k → (I₃ fzero k) ⊗ (A k q)) (A fzero q) (⊗-identityˡ (A fzero q)) side
  where
  side : ∀ j → fzero ≢ j → (I₃ fzero j) ⊗ (A j q) ≡ T₀
  side fzero ne = ⊥-elim (ne refl)
  side (fsuc j) _ = ⊗-zeroˡ (A (fsuc j) q)

mm₃-identityˡ A (fsuc fzero) q =
  sumFin-single (fsuc fzero) (λ k → (I₃ (fsuc fzero) k) ⊗ (A k q)) (A (fsuc fzero) q)
    (⊗-identityˡ (A (fsuc fzero) q)) side
  where
  side : ∀ j → fsuc fzero ≢ j → (I₃ (fsuc fzero) j) ⊗ (A j q) ≡ T₀
  side fzero _ = ⊗-zeroˡ (A fzero q)
  side (fsuc fzero) ne = ⊥-elim (ne refl)
  side (fsuc (fsuc j)) _ = ⊗-zeroˡ (A (fsuc (fsuc j)) q)

mm₃-identityˡ A (fsuc (fsuc fzero)) q =
  sumFin-single (fsuc (fsuc fzero)) (λ k → (I₃ (fsuc (fsuc fzero)) k) ⊗ (A k q)) (A (fsuc (fsuc fzero)) q)
    (⊗-identityˡ (A (fsuc (fsuc fzero)) q)) side
  where
  side : ∀ j → fsuc (fsuc fzero) ≢ j → (I₃ (fsuc (fsuc fzero)) j) ⊗ (A j q) ≡ T₀
  side fzero _ = ⊗-zeroˡ (A fzero q)
  side (fsuc fzero) _ = ⊗-zeroˡ (A (fsuc fzero) q)
  side (fsuc (fsuc fzero)) ne = ⊥-elim (ne refl)

-- 右单位：I₃ 的第 q 列只在 (q , q) 上是 T₁
mm₃-identityʳ : ∀ A p q → mm₃ A I₃ p q ≡ A p q
mm₃-identityʳ A p fzero =
  sumFin-single fzero (λ k → (A p k) ⊗ (I₃ k fzero)) (A p fzero) (⊗-identityʳ (A p fzero)) side
  where
  side : ∀ j → fzero ≢ j → (A p j) ⊗ (I₃ j fzero) ≡ T₀
  side fzero ne = ⊥-elim (ne refl)
  side (fsuc j) _ = ⊗-zeroʳ (A p (fsuc j))

mm₃-identityʳ A p (fsuc fzero) =
  sumFin-single (fsuc fzero) (λ k → (A p k) ⊗ (I₃ k (fsuc fzero))) (A p (fsuc fzero))
    (⊗-identityʳ (A p (fsuc fzero))) side
  where
  side : ∀ j → fsuc fzero ≢ j → (A p j) ⊗ (I₃ j (fsuc fzero)) ≡ T₀
  side fzero _ = ⊗-zeroʳ (A p fzero)
  side (fsuc fzero) ne = ⊥-elim (ne refl)
  side (fsuc (fsuc j)) _ = ⊗-zeroʳ (A p (fsuc (fsuc j)))

mm₃-identityʳ A p (fsuc (fsuc fzero)) =
  sumFin-single (fsuc (fsuc fzero)) (λ k → (A p k) ⊗ (I₃ k (fsuc (fsuc fzero)))) (A p (fsuc (fsuc fzero)))
    (⊗-identityʳ (A p (fsuc (fsuc fzero)))) side
  where
  side : ∀ j → fsuc (fsuc fzero) ≢ j → (A p j) ⊗ (I₃ j (fsuc (fsuc fzero))) ≡ T₀
  side fzero _ = ⊗-zeroʳ (A p fzero)
  side (fsuc fzero) _ = ⊗-zeroʳ (A p (fsuc fzero))
  side (fsuc (fsuc fzero)) ne = ⊥-elim (ne refl)

--------------------------------------------------------------------------------
-- 2. 伴随矩阵与逆恒等式（逐位；数值由内核对 3⁹ 个矩阵全枚举）
--------------------------------------------------------------------------------

-- 带符号的余子式：删去第 r 行、第 c 列，剩下的两行、两列按从小到大取，符号是 (−1)^(r+c)
cof₃ : Mat₃ → Fin 3 → Fin 3 → Trit
cof₃ M fzero fzero = minor₂ M (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero))
cof₃ M fzero (fsuc fzero) = negate (minor₂ M (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)))
cof₃ M fzero (fsuc (fsuc fzero)) = minor₂ M (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc fzero)
cof₃ M (fsuc fzero) fzero = negate (minor₂ M fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)))
cof₃ M (fsuc fzero) (fsuc fzero) = minor₂ M fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero))
cof₃ M (fsuc fzero) (fsuc (fsuc fzero)) = negate (minor₂ M fzero (fsuc (fsuc fzero)) fzero (fsuc fzero))
cof₃ M (fsuc (fsuc fzero)) fzero = minor₂ M fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero))
cof₃ M (fsuc (fsuc fzero)) (fsuc fzero) = negate (minor₂ M fzero (fsuc fzero) fzero (fsuc (fsuc fzero)))
cof₃ M (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = minor₂ M fzero (fsuc fzero) fzero (fsuc fzero)

-- 伴随矩阵：余子式矩阵的转置
adj₃ : Mat₃ → Mat₃
adj₃ M i j = cof₃ M j i

-- 伴随矩阵的外延性
adj₃-ext : ∀ {A B : Mat₃} → (∀ p q → A p q ≡ B p q) → ∀ i j → adj₃ A i j ≡ adj₃ B i j
adj₃-ext h fzero fzero = minor₂-ext _ _ _ _ h
adj₃-ext h fzero (fsuc fzero) = cong negate (minor₂-ext _ _ _ _ h)
adj₃-ext h fzero (fsuc (fsuc fzero)) = minor₂-ext _ _ _ _ h
adj₃-ext h (fsuc fzero) fzero = cong negate (minor₂-ext _ _ _ _ h)
adj₃-ext h (fsuc fzero) (fsuc fzero) = minor₂-ext _ _ _ _ h
adj₃-ext h (fsuc fzero) (fsuc (fsuc fzero)) = cong negate (minor₂-ext _ _ _ _ h)
adj₃-ext h (fsuc (fsuc fzero)) fzero = minor₂-ext _ _ _ _ h
adj₃-ext h (fsuc (fsuc fzero)) (fsuc fzero) = cong negate (minor₂-ext _ _ _ _ h)
adj₃-ext h (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = minor₂-ext _ _ _ _ h

-- 把矩阵的九个元按 mk 的次序装回去
mk-of : Mat₃ → Mat₃
mk-of N =
  mk (N fzero fzero) (N fzero (fsuc fzero)) (N fzero (fsuc (fsuc fzero)))
     (N (fsuc fzero) fzero) (N (fsuc fzero) (fsuc fzero)) (N (fsuc fzero) (fsuc (fsuc fzero)))
     (N (fsuc (fsuc fzero)) fzero) (N (fsuc (fsuc fzero)) (fsuc fzero)) (N (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 装回去逐位不变
mk-η : ∀ (M : Mat₃) i j → mk-of M i j ≡ M i j
mk-η M fzero fzero = refl
mk-η M fzero (fsuc fzero) = refl
mk-η M fzero (fsuc (fsuc fzero)) = refl
mk-η M (fsuc fzero) fzero = refl
mk-η M (fsuc fzero) (fsuc fzero) = refl
mk-η M (fsuc fzero) (fsuc (fsuc fzero)) = refl
mk-η M (fsuc (fsuc fzero)) fzero = refl
mk-η M (fsuc (fsuc fzero)) (fsuc fzero) = refl
mk-η M (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- 纯量阵：d · I₃
scaleI : Trit → Mat₃
scaleI d i j = d ⊗ I₃ i j

-- 右乘伴随矩阵：对九个元做全枚举的判定
AdjʳP : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Set
AdjʳP a b c d e f g h i =
  mat≡ᵇ (mm₃ (mk a b c d e f g h i) (adj₃ (mk a b c d e f g h i)))
        (scaleI (det₃ (mk a b c d e f g h i))) ≡ true

adjʳP? : ∀ a b c d e f g h i → Dec (AdjʳP a b c d e f g h i)
adjʳP? a b c d e f g h i = decBoolEq (mat≡ᵇ (mm₃ M (adj₃ M)) (scaleI (det₃ M))) true
  where
  M : Mat₃
  M = mk a b c d e f g h i

-- 内核必须把 19,683 个判定全部算完才能接受这里的 refl
adjʳ-enum : ∀ a b c d e f g h i → AdjʳP a b c d e f g h i
adjʳ-enum = isYes-holds (decAllTrit⁹ AdjʳP adjʳP?) refl

-- 左乘伴随矩阵：对九个元做全枚举的判定
AdjˡP : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Set
AdjˡP a b c d e f g h i =
  mat≡ᵇ (mm₃ (adj₃ (mk a b c d e f g h i)) (mk a b c d e f g h i))
        (scaleI (det₃ (mk a b c d e f g h i))) ≡ true

adjˡP? : ∀ a b c d e f g h i → Dec (AdjˡP a b c d e f g h i)
adjˡP? a b c d e f g h i = decBoolEq (mat≡ᵇ (mm₃ (adj₃ M) M) (scaleI (det₃ M))) true
  where
  M : Mat₃
  M = mk a b c d e f g h i

adjˡ-enum : ∀ a b c d e f g h i → AdjˡP a b c d e f g h i
adjˡ-enum = isYes-holds (decAllTrit⁹ AdjˡP adjˡP?) refl

-- 判定读成「任意矩阵装回 mk 之后」的布尔等式
adjʳ-of : ∀ N → mat≡ᵇ (mm₃ (mk-of N) (adj₃ (mk-of N))) (scaleI (det₃ (mk-of N))) ≡ true
adjʳ-of N =
  adjʳ-enum (N fzero fzero) (N fzero (fsuc fzero)) (N fzero (fsuc (fsuc fzero)))
            (N (fsuc fzero) fzero) (N (fsuc fzero) (fsuc fzero)) (N (fsuc fzero) (fsuc (fsuc fzero)))
            (N (fsuc (fsuc fzero)) fzero) (N (fsuc (fsuc fzero)) (fsuc fzero)) (N (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

adjˡ-of : ∀ N → mat≡ᵇ (mm₃ (adj₃ (mk-of N)) (mk-of N)) (scaleI (det₃ (mk-of N))) ≡ true
adjˡ-of N =
  adjˡ-enum (N fzero fzero) (N fzero (fsuc fzero)) (N fzero (fsuc (fsuc fzero)))
            (N (fsuc fzero) fzero) (N (fsuc fzero) (fsuc fzero)) (N (fsuc fzero) (fsuc (fsuc fzero)))
            (N (fsuc (fsuc fzero)) fzero) (N (fsuc (fsuc fzero)) (fsuc fzero)) (N (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 逆恒等式（右）：M · adj₃ M = (det₃ M) · I₃
mm₃-adjʳ : ∀ M p q → mm₃ M (adj₃ M) p q ≡ (det₃ M) ⊗ I₃ p q
mm₃-adjʳ M p q = trans step1 (trans step2 step3)
  where
  -- 一般的 M 换成装回 mk 的写法（两边同时换）
  step1 : mm₃ M (adj₃ M) p q ≡ mm₃ (mk-of M) (adj₃ (mk-of M)) p q
  step1 = sym (mm₃-cong (mk-of M) M (adj₃ (mk-of M)) (adj₃ M) p q (mk-η M) (adj₃-ext (mk-η M)))

  -- 全枚举给出的逐位等式
  step2 : mm₃ (mk-of M) (adj₃ (mk-of M)) p q ≡ (det₃ (mk-of M)) ⊗ I₃ p q
  step2 = mat≡ᵇ-true (mm₃ (mk-of M) (adj₃ (mk-of M))) (scaleI (det₃ (mk-of M))) (adjʳ-of M) p q

  -- 两边的行列式相同
  step3 : (det₃ (mk-of M)) ⊗ I₃ p q ≡ (det₃ M) ⊗ I₃ p q
  step3 = cong (λ d → d ⊗ I₃ p q) (det₃-ext (mk-η M))

-- 逆恒等式（左）：adj₃ M · M = (det₃ M) · I₃
mm₃-adjˡ : ∀ M p q → mm₃ (adj₃ M) M p q ≡ (det₃ M) ⊗ I₃ p q
mm₃-adjˡ M p q = trans step1 (trans step2 step3)
  where
  step1 : mm₃ (adj₃ M) M p q ≡ mm₃ (adj₃ (mk-of M)) (mk-of M) p q
  step1 = sym (mm₃-cong (adj₃ (mk-of M)) (adj₃ M) (mk-of M) M p q (adj₃-ext (mk-η M)) (mk-η M))

  step2 : mm₃ (adj₃ (mk-of M)) (mk-of M) p q ≡ (det₃ (mk-of M)) ⊗ I₃ p q
  step2 = mat≡ᵇ-true (mm₃ (adj₃ (mk-of M)) (mk-of M)) (scaleI (det₃ (mk-of M))) (adjˡ-of M) p q

  step3 : (det₃ (mk-of M)) ⊗ I₃ p q ≡ (det₃ M) ⊗ I₃ p q
  step3 = cong (λ d → d ⊗ I₃ p q) (det₃-ext (mk-η M))

--------------------------------------------------------------------------------
-- 3. 矩阵作用在向量上（向量 = 三个 Trit；铺成三列都相同的矩阵，取第 0 列）
--------------------------------------------------------------------------------

-- 向量的第 i 个分量
v-at : Trip3 → Fin 3 → Trit
v-at (a , b , c) fzero = a
v-at (a , b , c) (fsuc fzero) = b
v-at (a , b , c) (fsuc (fsuc fzero)) = c

-- 把向量铺成三列都相同的矩阵
vecMat : Trip3 → Mat₃
vecMat v k _ = v-at v k

-- 矩阵作用在向量上：第 i 个分量是 M · vecMat v 的第 (i , 0) 元
mv : Mat₃ → Trip3 → Fin 3 → Trit
mv M v i = mm₃ M (vecMat v) i fzero

-- 作用的结果写回向量
mvt : Mat₃ → Trip3 → Trip3
mvt M v = (mv M v fzero , mv M v (fsuc fzero) , mv M v (fsuc (fsuc fzero)))

mvt-at : ∀ M v i → v-at (mvt M v) i ≡ mv M v i
mvt-at M v fzero = refl
mvt-at M v (fsuc fzero) = refl
mvt-at M v (fsuc (fsuc fzero)) = refl

-- M · vecMat v 的每一列都是「M 作用在 v 上的结果」
mm₃-vecMat : ∀ M v j k → mm₃ M (vecMat v) j k ≡ mv M v j
mm₃-vecMat M v j k = refl

-- 分量全为零的向量被送到零
mv-zero : ∀ M v → (∀ k → v-at v k ≡ T₀) → ∀ i → mv M v i ≡ T₀
mv-zero M v h i =
  trans (sumFin-cong (λ k → trans (cong (λ x → (M i k) ⊗ x) (h k)) (⊗-zeroʳ (M i k))))
        (sumFin-zero {3})

-- 单位阵不动向量
mv-id : ∀ v i → mv I₃ v i ≡ v-at v i
mv-id v i = mm₃-identityˡ (vecMat v) i fzero

-- 矩阵逐位相等 ⇒ 作用相同
mv-ext : ∀ (A B : Mat₃) → (∀ p q → A p q ≡ B p q) → ∀ v i → mv A v i ≡ mv B v i
mv-ext A B h v i = mm₃-cong A B (vecMat v) (vecMat v) i fzero h (λ u w → refl)

-- 混合结合律（逐个分量）：(U · M) v = U (M v)
mv-assoc : ∀ U M v i → mv (mm₃ U M) v i ≡ mv U (mvt M v) i
mv-assoc U M v i =
  trans (mm₃-assoc U M (vecMat v) i fzero)
  (mm₃-cong U U (mm₃ M (vecMat v)) (vecMat (mvt M v)) i fzero (λ u w → refl)
            (λ u w → trans (mm₃-vecMat M v u w) (sym (mvt-at M v u))))

-- 三个分量逐个相等 ⇒ 三元组相等
trip₃-≡ : ∀ (a a′ b b′ c c′ : Trit) → a ≡ a′ → b ≡ b′ → c ≡ c′ → (a , b , c) ≡ (a′ , b′ , c′)
trip₃-≡ a a′ b b′ c c′ refl refl refl = refl

v-at-ext : ∀ u w → (∀ i → v-at u i ≡ v-at w i) → u ≡ w
v-at-ext (a , b , c) (a′ , b′ , c′) h =
  trip₃-≡ a a′ b b′ c c′ (h fzero) (h (fsuc fzero)) (h (fsuc (fsuc fzero)))

-- 左逆 ⇒ M 在向量上单射（逐个分量）
mv-inj : ∀ U M → (∀ p q → mm₃ U M p q ≡ I₃ p q) → ∀ v w →
         (∀ i → mv M v i ≡ mv M w i) → ∀ i → v-at v i ≡ v-at w i
mv-inj U M e v w h i = trans (half v i) (trans (mid i) (sym (half w i)))
  where
  -- v-at x i ≡ mv U (mvt M x) i
  half : ∀ x i → v-at x i ≡ mv U (mvt M x) i
  half x i =
    trans (sym (mv-id x i))
    (trans (sym (mv-ext (mm₃ U M) I₃ e x i))
           (mv-assoc U M x i))

  -- M 把 v、w 送到同一个向量 ⇒ 两个结果向量相等
  same : mvt M v ≡ mvt M w
  same = v-at-ext (mvt M v) (mvt M w)
           (λ k → trans (mvt-at M v k) (trans (h k) (sym (mvt-at M w k))))

  mid : ∀ i → mv U (mvt M v) i ≡ mv U (mvt M w) i
  mid i = cong (λ t → mv U t i) same

--------------------------------------------------------------------------------
-- 4. 奇异矩阵的非零核向量（候选按顺序试；对 3⁹ 个矩阵全枚举）
--------------------------------------------------------------------------------

z₃ : Trip3
z₃ = (T₀ , T₀ , T₀)

-- 零向量的每个分量都是零
z₃-at : ∀ k → v-at z₃ k ≡ T₀
z₃-at fzero = refl
z₃-at (fsuc fzero) = refl
z₃-at (fsuc (fsuc fzero)) = refl

-- 零向量的判定
zero? : Trip3 → Bool
zero? (a , b , c) = (a ≡ₜᵇ T₀) ∧ ((b ≡ₜᵇ T₀) ∧ (c ≡ₜᵇ T₀))

zero-z₃ : zero? z₃ ≡ true
zero-z₃ = refl

-- 「M 把 v 送到零向量」的判定
mv-zero? : Mat₃ → Trip3 → Bool
mv-zero? M v =
  (mv M v fzero ≡ₜᵇ T₀) ∧ ((mv M v (fsuc fzero) ≡ₜᵇ T₀) ∧ (mv M v (fsuc (fsuc fzero)) ≡ₜᵇ T₀))

-- 「非零核向量」的判定
ker? : Mat₃ → Trip3 → Bool
ker? M v = (not (zero? v)) ∧ mv-zero? M v

-- 伴随矩阵的第 j 列
adj-col : Mat₃ → Fin 3 → Trip3
adj-col M j = (adj₃ M fzero j , adj₃ M (fsuc fzero) j , adj₃ M (fsuc (fsuc fzero)) j)

-- 候选：先试伴随矩阵的三个列，再试全部 27 个向量。
--   顺序只是为了省内核时间：det₃ M ≡ T₀ 时 M · adj₃ M 的每一列都被送到零（mm₃-adjʳ）；
--   「伴随矩阵非零的情形 [直觉·未验证：秩 2 时伴随矩阵非零；没有在内核里证，枚举也不依赖它]」在前三个里就找到。
cands : Mat₃ → List Trip3
cands M = adj-col M fzero ∷ adj-col M (fsuc fzero) ∷ adj-col M (fsuc (fsuc fzero)) ∷ all-trip

-- 合取的右因子可以换（左因子相同）
∧-congʳ : ∀ a b b′ → b ≡ b′ → (a ∧ b) ≡ (a ∧ b′)
∧-congʳ true b b′ h = h
∧-congʳ false b b′ h = refl

-- 矩阵逐位相等 ⇒ 核向量的判定相同
ker?-ext : ∀ (A B : Mat₃) → (∀ p q → A p q ≡ B p q) → ∀ v → ker? A v ≡ ker? B v
ker?-ext A B h v = ∧-congʳ (not (zero? v)) (mv-zero? A v) (mv-zero? B v) (cong₂ _∧_ c₀ (cong₂ _∧_ c₁ c₂))
  where
  c₀ : (mv A v fzero ≡ₜᵇ T₀) ≡ (mv B v fzero ≡ₜᵇ T₀)
  c₀ = cong (λ x → x ≡ₜᵇ T₀) (mv-ext A B h v fzero)

  c₁ : (mv A v (fsuc fzero) ≡ₜᵇ T₀) ≡ (mv B v (fsuc fzero) ≡ₜᵇ T₀)
  c₁ = cong (λ x → x ≡ₜᵇ T₀) (mv-ext A B h v (fsuc fzero))

  c₂ : (mv A v (fsuc (fsuc fzero)) ≡ₜᵇ T₀) ≡ (mv B v (fsuc (fsuc fzero)) ≡ₜᵇ T₀)
  c₂ = cong (λ x → x ≡ₜᵇ T₀) (mv-ext A B h v (fsuc (fsuc fzero)))

-- 全枚举的判定：det = 0 ⇒ 候选里有一个非零核向量
KerP : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Set
KerP a b c d e f g h i =
  ((det₃ (mk a b c d e f g h i)) ≡ₜᵇ T₀) ≡ true →
  any (ker? (mk a b c d e f g h i)) (cands (mk a b c d e f g h i)) ≡ true

kerP? : ∀ a b c d e f g h i → Dec (KerP a b c d e f g h i)
kerP? a b c d e f g h i = decBoolEq ((det₃ M) ≡ₜᵇ T₀) true →? decBoolEq (any (ker? M) (cands M)) true
  where
  M : Mat₃
  M = mk a b c d e f g h i

-- 内核必须把 19,683 个判定全部算完才能接受这里的 refl
ker-enum : ∀ a b c d e f g h i → KerP a b c d e f g h i
ker-enum = isYes-holds (decAllTrit⁹ KerP kerP?) refl

-- 装回 mk 的写法上：det = 0 ⇒ 候选里有一个非零核向量
ker-any : ∀ N → det₃ (mk-of N) ≡ T₀ → any (ker? (mk-of N)) (cands (mk-of N)) ≡ true
ker-any N d0 =
  ker-enum (N fzero fzero) (N fzero (fsuc fzero)) (N fzero (fsuc (fsuc fzero)))
           (N (fsuc fzero) fzero) (N (fsuc fzero) (fsuc fzero)) (N (fsuc fzero) (fsuc (fsuc fzero)))
           (N (fsuc (fsuc fzero)) fzero) (N (fsuc (fsuc fzero)) (fsuc fzero)) (N (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))
           (≡→≡ₜᵇ (det₃ (mk-of N)) T₀ d0)

-- 行列式为零的矩阵有非零核向量
ker-vec : ∀ M → det₃ M ≡ T₀ → Σ Trip3 (λ v → ker? M v ≡ true)
ker-vec M d0 =
  (proj₁ w) , trans (sym (ker?-ext (mk-of M) M (mk-η M) (proj₁ w))) (T→≡true (proj₂ w))
  where
  w : Σ Trip3 (λ v → T (ker? (mk-of M) v))
  w = let p = any-witness (cands (mk-of M))
                         (any⁻ (ker? (mk-of M)) (cands (mk-of M))
                               (≡true→T (ker-any (mk-of M) (trans (det₃-ext (mk-η M)) d0))))
      in (proj₁ p) , (proj₁ (proj₂ p))

--------------------------------------------------------------------------------
-- 5. 左逆 ⇒ 行列式不为零
--------------------------------------------------------------------------------

-- 合取里留下左边、右边
∧-keepˡ : ∀ a b → (a ∧ b) ≡ true → a ≡ true
∧-keepˡ true b h = refl
∧-keepˡ false b ()

∧-keepʳ : ∀ a b → (a ∧ b) ≡ true → b ≡ true
∧-keepʳ true b h = h
∧-keepʳ false b ()

not-T→F : ∀ b → not b ≡ true → b ≡ false
not-T→F true h = ⊥-elim (bool-false-true h)
not-T→F false h = refl

-- 「被送到零向量」的判定为 true ⇒ 每个分量都是零
mv-zero?-true : ∀ M v → mv-zero? M v ≡ true → ∀ i → mv M v i ≡ T₀
mv-zero?-true M v h fzero = ≡ₜᵇ-true _ _ (∧-keepˡ (mv M v fzero ≡ₜᵇ T₀) ((mv M v (fsuc fzero) ≡ₜᵇ T₀) ∧ (mv M v (fsuc (fsuc fzero)) ≡ₜᵇ T₀)) h)
mv-zero?-true M v h (fsuc fzero) = ≡ₜᵇ-true _ _ (∧-keepˡ (mv M v (fsuc fzero) ≡ₜᵇ T₀) (mv M v (fsuc (fsuc fzero)) ≡ₜᵇ T₀) (∧-keepʳ (mv M v fzero ≡ₜᵇ T₀) ((mv M v (fsuc fzero) ≡ₜᵇ T₀) ∧ (mv M v (fsuc (fsuc fzero)) ≡ₜᵇ T₀)) h))
mv-zero?-true M v h (fsuc (fsuc fzero)) = ≡ₜᵇ-true _ _ (∧-keepʳ (mv M v (fsuc fzero) ≡ₜᵇ T₀) (mv M v (fsuc (fsuc fzero)) ≡ₜᵇ T₀) (∧-keepʳ (mv M v fzero ≡ₜᵇ T₀) ((mv M v (fsuc fzero) ≡ₜᵇ T₀) ∧ (mv M v (fsuc (fsuc fzero)) ≡ₜᵇ T₀)) h))

-- 核向量的判定为 true ⇒ 非零，且被送到零向量
ker?-true : ∀ M v → ker? M v ≡ true → (zero? v ≡ false) × (∀ i → mv M v i ≡ T₀)
ker?-true M v h =
  not-T→F (zero? v) (∧-keepˡ (not (zero? v)) (mv-zero? M v) h) ,
  mv-zero?-true M v (∧-keepʳ (not (zero? v)) (mv-zero? M v) h)

-- 零判定为 false 的向量不是零向量
zero?-F→≢z₃ : ∀ v → zero? v ≡ false → v ≡ z₃ → ⊥
zero?-F→≢z₃ v f eq = bool-false-true (trans (sym f) (trans (cong zero? eq) zero-z₃))

-- 有左逆的矩阵行列式不为零：
--   若 det₃ M ≡ T₀，取非零核向量 v：M 把 v 与零向量送到同一个向量，左逆推出 M 在向量上单射，于是 v 是零向量，矛盾
left-inv→det≠0 : ∀ U M → (∀ p q → mm₃ U M p q ≡ I₃ p q) → det₃ M ≢ T₀
left-inv→det≠0 U M e d0 =
  zero?-F→≢z₃ (proj₁ w) (proj₁ rd)
    (v-at-ext (proj₁ w) z₃ (mv-inj U M e (proj₁ w) z₃ hmv))
  where
  w : Σ Trip3 (λ v → ker? M v ≡ true)
  w = ker-vec M d0

  rd : (zero? (proj₁ w) ≡ false) × (∀ i → mv M (proj₁ w) i ≡ T₀)
  rd = ker?-true M (proj₁ w) (proj₂ w)

  -- M 把核向量与零向量送到同一个向量
  hmv : ∀ i → mv M (proj₁ w) i ≡ mv M z₃ i
  hmv i = trans (proj₂ rd i) (sym (mv-zero M z₃ z₃-at i))

--------------------------------------------------------------------------------
-- 6. 行列式不为零 ⇒ 有双边的逆；可逆矩阵的乘积可逆
--------------------------------------------------------------------------------

-- Trit 的乘法逆（T₀ 上随便取一个值；只在非零时使用）
trit-inv : Trit → Trit
trit-inv T₀ = T₀
trit-inv T₁ = T₁
trit-inv T₂ = T₂

trit-inv-cancel : ∀ d → d ≢ T₀ → (trit-inv d) ⊗ d ≡ T₁
trit-inv-cancel T₀ ne = ⊥-elim (ne refl)
trit-inv-cancel T₁ ne = refl
trit-inv-cancel T₂ ne = refl

-- 矩阵的逆：(det₃ M)⁻¹ · adj₃ M
minv : Mat₃ → Mat₃
minv M i j = (trit-inv (det₃ M)) ⊗ (adj₃ M i j)

-- 行列式不为零的矩阵有双边的逆
det≠0→inv : ∀ M → det₃ M ≢ T₀ →
            (∀ p q → mm₃ M (minv M) p q ≡ I₃ p q) × (∀ p q → mm₃ (minv M) M p q ≡ I₃ p q)
det≠0→inv M ne = right , left
  where
  -- c · I₃ 的 (p , q) 元，其中 c 是 Trit
  finish : ∀ c p q → c ≡ T₁ → (c ⊗ I₃ p q) ≡ I₃ p q
  finish c p q h = trans (cong (λ x → x ⊗ (I₃ p q)) h) (⊗-identityˡ (I₃ p q))

  -- 右逆：M · ((d⁻¹) · adj₃ M) = (d⁻¹) ⊗ (d ⊗ I₃) = ((d⁻¹) ⊗ d) ⊗ I₃ = I₃
  right : ∀ p q → mm₃ M (minv M) p q ≡ I₃ p q
  right p q =
    trans (mm₃-scaleʳ (trit-inv (det₃ M)) M (adj₃ M) p q)
    (trans (cong (λ x → (trit-inv (det₃ M)) ⊗ x) (mm₃-adjʳ M p q))
    (trans (sym (⊗-assoc (trit-inv (det₃ M)) (det₃ M) (I₃ p q)))
           (finish ((trit-inv (det₃ M)) ⊗ (det₃ M)) p q (trit-inv-cancel (det₃ M) ne))))

  -- 左逆：(d⁻¹) · adj₃ M) · M = (d⁻¹) ⊗ (d ⊗ I₃) = I₃
  left : ∀ p q → mm₃ (minv M) M p q ≡ I₃ p q
  left p q =
    trans (mm₃-scaleˡ (trit-inv (det₃ M)) (adj₃ M) M p q)
    (trans (cong (λ x → (trit-inv (det₃ M)) ⊗ x) (mm₃-adjˡ M p q))
    (trans (sym (⊗-assoc (trit-inv (det₃ M)) (det₃ M) (I₃ p q)))
           (finish ((trit-inv (det₃ M)) ⊗ (det₃ M)) p q (trit-inv-cancel (det₃ M) ne))))

-- 逆的行列式也不为零：M 是 minv M 的左逆
det-minv≠0 : ∀ M → det₃ M ≢ T₀ → det₃ (minv M) ≢ T₀
det-minv≠0 M ne = left-inv→det≠0 M (minv M) (proj₁ (det≠0→inv M ne))

-- 可逆矩阵的乘积可逆：X · Y 以 (minv Y) · (minv X) 为左逆
--   (Y⁻¹ X⁻¹)(X Y) = Y⁻¹ (X⁻¹ (X Y)) = Y⁻¹ ((X⁻¹ X) Y) = Y⁻¹ Y = I₃
mm₃-det-closed : ∀ X Y → det₃ X ≢ T₀ → det₃ Y ≢ T₀ → det₃ (mm₃ X Y) ≢ T₀
mm₃-det-closed X Y nx ny =
  left-inv→det≠0 (mm₃ (minv Y) (minv X)) (mm₃ X Y) e
  where
  -- X⁻¹ · (X · Y) = Y
  inner : ∀ u w → mm₃ (minv X) (mm₃ X Y) u w ≡ Y u w
  inner u w =
    trans (sym (mm₃-assoc (minv X) X Y u w))
    (trans (mm₃-cong (mm₃ (minv X) X) I₃ Y Y u w (proj₂ (det≠0→inv X nx)) (λ u′ w′ → refl))
           (mm₃-identityˡ Y u w))

  -- (Y⁻¹ X⁻¹) · (X Y) = Y⁻¹ Y
  s1 : ∀ p q → mm₃ (mm₃ (minv Y) (minv X)) (mm₃ X Y) p q ≡ mm₃ (minv Y) Y p q
  s1 p q =
    trans (mm₃-assoc (minv Y) (minv X) (mm₃ X Y) p q)
          (mm₃-cong (minv Y) (minv Y) (mm₃ (minv X) (mm₃ X Y)) Y p q (λ u′ q′ → refl) inner)

  e : ∀ p q → mm₃ (mm₃ (minv Y) (minv X)) (mm₃ X Y) p q ≡ I₃ p q
  e p q = trans (s1 p q) (proj₂ (det≠0→inv Y ny) p q)
