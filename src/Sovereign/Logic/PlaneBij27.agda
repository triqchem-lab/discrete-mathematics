{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.PlaneBij27
-- 双射：规范坐标 (k , Y)（k 在表里，Y 归一化且可逆）↔ 全可逆的二维平面（按 SamePlane 分类）。
--
-- 数学背景：M₃(F₃) 里的二维平面 span{U , V} 叫「全可逆」（PlaneCanon27.GoodPair）。
-- 平面有好多组生成元，所以「平面」在内核里记成「一组生成元 + 全可逆的证明」（GoodPlane），
-- 两组生成元记同一个平面当且仅当它们互相包含（SamePlane）；按它分类是等价分类
-- （same-plane-refl / same-plane-sym / same-plane-trans）。
-- 映射 Φ : (k , Y) ↦ span{Y , Y·repOf k} 取 k 在表里（144 份的代表元）、
-- Y 归一化（9 个坐标里首个非零分量为 1）且可逆。三件事合起来就是「到等价类上的双射」（ClassBij）：
--   (i)   良定义：像是全可逆平面——Y 可逆、span{I , repOf k} 全可逆（F27Reps.reps-no-eigᵖ、
--         PlaneSameOrbit27.no-eigᵐ→GoodPair），左乘可逆矩阵保持全可逆（PlaneTransport27.GoodPair-act）；
--   (ii)  盖住：每个全可逆平面都等于某个像（surj→canon 把 PlaneSurj27.orbit-surj 的结果整理成规范坐标）；
--   (iii) 分离：两个像是同一个平面 ⇒ k 相同、Y 逐位相同（PlaneOrbits27.orbit-inj）。
-- 计数：每个 k 配 nrmCount 个归一化可逆矩阵，规范坐标的个数 sumConst copies nrmCount
--   = 144 × 5,616 = 808,704（canon-count-144·5616、canon-count）。
--
-- 本模块的定义与定理：
--   Canon / GoodPlane、_same-plane_ / _same-coords_、ClassBij（「到等价类上的双射」的记录）
--   ★ image-good            规范坐标的像是全可逆平面
--   ★ same-plane-refl / -sym / -trans   same-plane 是等价关系
--   ★ surj→canon            满射的结果整理成规范坐标（canon-plane-bij 的 covers 字段的内容）
--   ★★ canon-plane-bij      规范坐标 ↔ 全可逆平面（按 SamePlane 分类）
--   ★ sumConst-times        sumConst n c ≡ n * c
--   ★ sumConst-readings     把两端的读数代入：sumConst m n ≡ c * d
--   ★★ canon-count-144·5616 规范坐标的个数 sumConst copies nrmCount ≡ 144 * 5616
--   ★★ canon-count          规范坐标的个数 sumConst copies nrmCount ≡ 808704
--
-- 诚实边界：「平面的个数」这里是对规范坐标数出来的：sumConst copies nrmCount 是
--   「表里每一份（copies = 144）各数一遍 nrmCount」的算术写法，没有给类型 Canon 另写基数定理；
--   靠 canon-plane-bij 才能读成「GoodPlane 按 same-plane 分类的类数」。
--   copies = 144、nrmCount = 5,616 是 F27Copies.copies-144、NrmCount27.nrmCount-5616 的全枚举读数；
--   copies * nrmCount ≡ 808704 那一步是算术（NrmCount27.copies·nrmCount 的 refl）。
--
-- 工程注意：接住 Σ 型的结果要用按模式匹配的函数（surj→canon），类型里只有模式变量。
--   不要在 where 里用投影（sr = orbit-surj U V g；Y = proj₂ (proj₁ sr)）再写出带 mm₃ Y I₃ 的签名：
--   内核做转换检查时会把 where 里的名字逐层展开成整条证明链。2026-12-17 探针实测：
--   只用 where 投影的 covers 一条 67 秒（峰值 4.2 GB），改成模式匹配后 10 秒
--   （探针，不含计数一节与它的 import；整个模块 19.6 秒，多出来的 9 秒多（19.6 − 10.3）是重新检查
--   NrmCount27 / F27Copies 这两个枚举模块的导入闭包）。
--   计数的定理直接写在 sumConst copies nrmCount 上：定理两端若是「只差一次定义展开」的闭项
--   （canonCount 对 sumConst copies nrmCount），内核会把闭项整个归约，实测多 12 秒；
--   读数代入走带变量的引理（sumConst-readings），不在内核里拿 copies * nrmCount 这样的闭项做逐字比较
--   （一份这样的探针 92 秒耗尽 6 GB 堆）。
-- 0 postulate / 0 洞 / 0 REWRITE 规则。
module Sovereign.Logic.PlaneBij27 where

open import Data.Bool using (true)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Data.Fin using (Fin)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; cong; cong₂)
open import Sovereign.Base.Trit using (T₀)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.F27Copies using (copies; copies-144)
open import Sovereign.Logic.F27Reps using (repOf; reps-no-eigᵖ)
open import Sovereign.Logic.PlaneCanon27 using (GoodPair; SamePlane; SamePlane-sym; SamePlane-trans; SamePlane-gen-eq)
open import Sovereign.Logic.PlaneTransport27 using (GoodPair-act)
open import Sovereign.Logic.PlaneOrbits27 using (nrm?; orbit-inj)
open import Sovereign.Logic.PlaneSameOrbit27 using (no-eigᵐ→GoodPair)
open import Sovereign.Logic.PlaneSurj27 using (orbit-surj)
open import Sovereign.Logic.NrmCount27 using (nrmCount; nrmCount-5616; copies·nrmCount)

------------------------------------------------------------------------
-- §1 规范坐标、好平面、两种「相同」
------------------------------------------------------------------------

-- 规范坐标：k 在表里，Y 归一化且可逆
Canon : Set
Canon = Σ (Fin 144 × Mat₃) (λ (k , Y) → det₃ Y ≢ T₀ × nrm? Y ≡ true)

-- 好平面：一组生成元，加全可逆的证明（同一个平面有多种写法）
GoodPlane : Set
GoodPlane = Σ Mat₃ (λ U → Σ Mat₃ (λ V → GoodPair U V))

-- 两组生成元张成同一个平面
_same-plane_ : GoodPlane → GoodPlane → Set
(U , V , _) same-plane (U′ , V′ , _) = SamePlane U V U′ V′

-- 规范坐标相同：k 相同，Y 逐位相同
_same-coords_ : Canon → Canon → Set
((k , Y) , _) same-coords ((k′ , Y′) , _) = k ≡ k′ × (∀ p q → Y p q ≡ Y′ p q)

-- ★ same-plane 是等价关系（证明分量不参与；三个都是 PlaneCanon27 的定理）
same-plane-refl : ∀ P → P same-plane P
same-plane-refl (U , V , _) = SamePlane-gen-eq U V V (λ p q → refl)

same-plane-sym : ∀ P P′ → P same-plane P′ → P′ same-plane P
same-plane-sym (U , V , _) (U′ , V′ , _) h = SamePlane-sym U V U′ V′ h

same-plane-trans : ∀ P Q R → P same-plane Q → Q same-plane R → P same-plane R
same-plane-trans (U , V , _) (A , B , _) (U′ , V′ , _) h k = SamePlane-trans U V A B U′ V′ h k

------------------------------------------------------------------------
-- §2 像
------------------------------------------------------------------------

-- ★ 规范坐标的像是全可逆平面：span{I , repOf k} 全可逆，左乘可逆的 Y 保持全可逆
image-good : ∀ k Y → det₃ Y ≢ T₀ → GoodPair (mm₃ Y I₃) (mm₃ Y (repOf k))
image-good k Y dy =
  GoodPair-act Y I₃ (repOf k) dy (no-eigᵐ→GoodPair (repOf k) (reps-no-eigᵖ k))

-- 像：span{Y·I , Y·repOf k}
image : Canon → GoodPlane
image ((k , Y) , dy , ny) = (mm₃ Y I₃) , (mm₃ Y (repOf k)) , image-good k Y dy

------------------------------------------------------------------------
-- §3 到等价类上的双射
------------------------------------------------------------------------

-- 「f : A → B 是到 B 的 ≈-等价类上的双射」：每个 b 都等价于某个像；两个像等价 ⇒ 原像相同
record ClassBij (A B : Set) (_≈_ : B → B → Set) (_~_ : A → A → Set) : Set where
  field
    to : A → B
    covers : (b : B) → Σ A (λ a → to a ≈ b)
    separates : (a a′ : A) → to a ≈ to a′ → a ~ a′

-- ★ 盖住的一半：满射给出的 (k , Y , 证明) 就是规范坐标，它的像与原来的平面是同一个平面
--   （按模式匹配接住 Σ——类型里只有模式变量，见头注的工程注意）
surj→canon : ∀ U V (g : GoodPair U V) →
  Σ (Fin 144 × Mat₃)
    (λ (k , Y) → det₃ Y ≢ T₀ × nrm? Y ≡ true ×
                 SamePlane U V (mm₃ Y I₃) (mm₃ Y (repOf k))) →
  Σ Canon (λ c → image c same-plane (U , V , g))
surj→canon U V g ((k , Y) , detY , nrmY , same) =
  ((k , Y) , detY , nrmY) , SamePlane-sym U V (mm₃ Y I₃) (mm₃ Y (repOf k)) same

-- ★★ 规范坐标 ↔ 全可逆平面（按 SamePlane 分类）
canon-plane-bij : ClassBij Canon GoodPlane _same-plane_ _same-coords_
canon-plane-bij = record { to = image ; covers = covers ; separates = separates }
  where
  -- 盖住：PlaneSurj27.orbit-surj
  covers : (P : GoodPlane) → Σ Canon (λ c → image c same-plane P)
  covers (U , V , g) = surj→canon U V g (orbit-surj U V g)

  -- 分离：PlaneOrbits27.orbit-inj（两边都归一化、第二个可逆）
  separates : (c c′ : Canon) → image c same-plane image c′ → c same-coords c′
  separates ((k , Y) , dy , ny) ((k′ , Y′) , dy′ , ny′) sp =
    orbit-inj Y Y′ k k′ dy′ ny ny′ sp

------------------------------------------------------------------------
-- §4 计数
------------------------------------------------------------------------

-- 对 n 个位置各数一遍 c，相加
sumConst : ℕ → ℕ → ℕ
sumConst zero c = zero
sumConst (suc n) c = c + sumConst n c

-- ★ 各数一遍 c 的和就是 n · c
sumConst-times : ∀ n c → sumConst n c ≡ n * c
sumConst-times zero c = refl
sumConst-times (suc n) c = cong (λ m → c + m) (sumConst-times n c)

-- ★ 把两端的读数代入：m = c、n = d 时 sumConst m n = c * d
--   （m、c、n、d 都是变量；读数 copies-144 / nrmCount-5616 在实例里代入）
sumConst-readings : ∀ m c n d → m ≡ c → n ≡ d → sumConst m n ≡ c * d
sumConst-readings m c n d hm hn = trans (sumConst-times m n) (cong₂ _*_ hm hn)

-- ★★ 规范坐标的个数 = 144 × 5,616：表里每一份（copies = 144）各配 nrmCount = 5,616 个归一化可逆矩阵
--   （sumConst copies nrmCount 就是「规范坐标的个数」：对表里的每一份各数一遍 nrmCount）
canon-count-144·5616 : sumConst copies nrmCount ≡ 144 * 5616
canon-count-144·5616 = sumConst-readings copies 144 nrmCount 5616 copies-144 nrmCount-5616

-- ★★ 规范坐标的个数 = 808,704（copies * nrmCount ≡ 808704 那一步是 NrmCount27.copies·nrmCount 的 refl）
canon-count : sumConst copies nrmCount ≡ 808704
canon-count = trans (sumConst-times copies nrmCount) copies·nrmCount
