{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.PlaneSurj27
-- 满射：(k , Y) ↦ Y·span{I, repOf k}（k 在表里，Y 可逆且归一化）盖住每一个全可逆的二维平面。
--
-- 数学背景：M₃(F₃) 里的二维平面 span{U, V} 叫「全可逆」（PlaneCanon27.GoodPair）：9 个元素里只有零矩阵的行列式为零。
-- 证明分四步，每一步用的都是库里已有的定理：
--   ① 平面的第一个生成元 U 可逆（GoodPair-U-inv），过 U 的平面都是 U·span{I, r}，r 是规范代表元
--      （PlaneTransport27.through-X-ex）；
--   ② r 落在表里某一份 S(repOf k) 里，写成 x·I + y·R + z·R²（good-in-copy：F27Reps.copies-classify 给 k，
--      F27SpanEq.InSpan→In-S 读出参数）；
--   ③ 同一份里过 I 的平面在同一个轨道里：可逆的 Z 使 span{Z, Z·R} = span{I, x·I + y·R + z·R²}
--      （PlaneSameOrbit27.same-orbit）；
--   ④ span{U, V} = W·span{I, R}，W = U·Z 可逆（Mat3Ring.mm₃-det-closed）；再按 W 的首个非零分量整体数乘，
--      得到归一化（nrm?-scale）、仍可逆（det₃-scale）的 Y，平面不变（PlaneOrbits27.samePlane-act-scale）。
--
-- 本模块的定理：
--   ★ GoodPair-U-inv   全可逆平面的第一个生成元可逆
--   ★ good-00→noEig    r₀₀ = 0、GoodPair I r ⇒ r 的 9 个坐标无特征值
--   ★ good-in-copy     规范代表元落在表里某一份里：给出 k 与参数 s，逐位等于、无特征值
--   ★ det≠0→fnz≠0      行列式不为零 ⇒ 9 个坐标里首个非零分量不为零
--   ★ nrm?-scale       按首个非零分量的逆整体数乘后归一化
--   ★ det₃-scale       被非零数整体数乘后仍可逆
--   ★★ orbit-surj      ∀ U V → GoodPair U V → 存在 k、Y：Y 可逆、归一化，span{U, V} = span{Y, Y·repOf k}
--
-- 诚实边界：这里只说「存在 k 与 Y」。k、Y 的唯一性是 PlaneOrbits27.orbit-inj（前提 Y、Y′ 都归一化且 Y′ 可逆），
-- 没有在这里合起来；也没有计数——144 × 5,616 = 808,704 是算术（NrmCount27.copies·nrmCount），
-- 「好平面恰 808,704 个」要等双射的陈述（P3）。
-- Python 对照：engineering/kernel_checks/probe-27-bridge/surj_precheck.py（S1–S5，2026-12-17 实测 7 秒左右：7.1、7.7、7.2 秒）。
-- 0 postulate / 0 洞 / 0 REWRITE 规则。
module Sovereign.Logic.PlaneSurj27 where

open import Data.Bool using (Bool; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊕-identityˡ; ⊕-identityʳ; ⊗-identityˡ; ⊗-zeroˡ)
open import Sovereign.Algebra.RingTheory.ExactSequence using (T₁≢T₀)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; I₃; det₃-ext; det₃-I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.F27Copies using (Trip3; span-par; no-eigᵐ)
open import Sovereign.Logic.F27Reps using (repOf; repOf²; copies-classify; InSpan-elem-cong; no-eigᵐ-cong; span-par-self)
open import Sovereign.Logic.F27Gen using (genN; genN²)
open import Sovereign.Logic.F27Span using (InSpan)
open import Sovereign.Logic.F27SpanEq using (InSpan→In-S)
open import Sovereign.Logic.F27MulLin using (mm₃-scaleˡ)
open import Sovereign.Logic.Mat3Ring using (mk-of; mk-η; mm₃-identityˡ; mm₃-identityʳ; mm₃-assoc; mm₃-det-closed;
                                           trit-inv; trit-inv-cancel; scaleI)
open import Sovereign.Logic.OrbitCount27 using (noEig; mk)
open import Sovereign.Logic.MatrixEnum27 using (firstNonZero; isOne)
open import Sovereign.Logic.PlaneCanon27 using (GoodPair; InPl-U; lin₂; SamePlane; SamePlane-sym; SamePlane-trans;
                                                 SamePlane→GoodPair; SamePlane-gen-eq; canonRepᵐ-00;
                                                 mk-coords; GoodPair→noEig; fnz∈; fnz⊗)
open import Sovereign.Logic.PlaneOrbits27 using (coords₉; coords₉-scale; nrm?; span-par-lin₂; samePlane-act-scale)
open import Sovereign.Logic.PlaneTransport27 using (through-X-ex; SamePlane-act; SamePlane-gen-eq₂)
open import Sovereign.Logic.PlaneSameOrbit27 using (noEig-cong-diag; same-orbit)

------------------------------------------------------------------------
-- §1 全可逆平面的生成元可逆
------------------------------------------------------------------------

-- lin₂ a 0 U V 逐位是 a·U
lin₂-₀ʳ : ∀ a U V p q → lin₂ a T₀ U V p q ≡ a ⊗ (U p q)
lin₂-₀ʳ a U V p q =
  trans (cong (λ w → (a ⊗ (U p q)) ⊕ w) (⊗-zeroˡ (V p q))) (⊕-identityʳ (a ⊗ (U p q)))

-- lin₂ 1 0 U V 逐位是 U
lin₂-₁₀ : ∀ U V p q → lin₂ T₁ T₀ U V p q ≡ U p q
lin₂-₁₀ U V p q = trans (lin₂-₀ʳ T₁ U V p q) (⊗-identityˡ (U p q))

-- ★ 全可逆平面的第一个生成元可逆：U = lin₂ 1 0 U V，而系数 1 ≠ 0 迫使行列式不为零
GoodPair-U-inv : ∀ U V → GoodPair U V → det₃ U ≢ T₀
GoodPair-U-inv U V g hz = T₁≢T₀ (proj₁ (g T₁ T₀ step))
  where
  step : det₃ (lin₂ T₁ T₀ U V) ≡ T₀
  step = trans (det₃-ext (lin₂-₁₀ U V)) hz

------------------------------------------------------------------------
-- §2 规范代表元的 9 个坐标无特征值
------------------------------------------------------------------------

-- ★ r₀₀ = 0 且过 I 的平面 span{I, r} 全可逆 ⇒ noEig（r 的 9 个坐标）为 true
--   （PlaneCanon27.GoodPair→noEig 只对 mk T₀ 的写法陈述；这里用 mk-coords 装回去）
good-00→noEig :
  ∀ r → r fzero fzero ≡ T₀ → GoodPair I₃ r →
  noEig (r fzero fzero) (r fzero (fsuc fzero)) (r fzero (fsuc (fsuc fzero)))
       (r (fsuc fzero) fzero) (r (fsuc fzero) (fsuc fzero)) (r (fsuc fzero) (fsuc (fsuc fzero)))
       (r (fsuc (fsuc fzero)) fzero) (r (fsuc (fsuc fzero)) (fsuc fzero))
       (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ≡ true
good-00→noEig r r00 g =
  trans (noEig-cong-diag T₀ q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ (r fzero fzero)
           (r (fsuc fzero) (fsuc fzero)) (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) r00 refl refl)
        (GoodPair→noEig q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ g′)
  where
  q₁ = r fzero (fsuc fzero)
  q₂ = r fzero (fsuc (fsuc fzero))
  q₃ = r (fsuc fzero) fzero
  q₄ = r (fsuc fzero) (fsuc fzero)
  q₅ = r (fsuc fzero) (fsuc (fsuc fzero))
  q₆ = r (fsuc (fsuc fzero)) fzero
  q₇ = r (fsuc (fsuc fzero)) (fsuc fzero)
  q₈ = r (fsuc (fsuc fzero)) (fsuc (fsuc fzero))

  -- span{I, r} = span{I, mk T₀ (r 的 8 个坐标)}，全可逆随之过去
  g′ : GoodPair I₃ (mk T₀ q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈)
  g′ = SamePlane→GoodPair I₃ r I₃ (mk T₀ q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈)
         (SamePlane-gen-eq I₃ r (mk T₀ q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈) (λ p q → sym (mk-coords r r00 p q))) g

------------------------------------------------------------------------
-- §3 规范代表元落在表里某一份里
------------------------------------------------------------------------

-- span-par N N² (0 , 1 , 0) 逐位是 N
span-par-₀₁₀ : ∀ N N2 p q → span-par N N2 (T₀ , T₁ , T₀) p q ≡ N p q
span-par-₀₁₀ N N2 p q =
  trans (span-par-lin₂ N N2 T₀ T₁ p q)
  (trans (cong (λ w → w ⊕ (T₁ ⊗ (N p q))) (⊗-zeroˡ (I₃ p q)))
         (trans (⊕-identityˡ (T₁ ⊗ (N p q))) (⊗-identityˡ (N p q))))

-- ★ 规范代表元 r 落在表里某一份里：给出 k 与参数 s = (x , y , z)，
--   使 span-par (repOf k) (repOf² k) s 逐位等于 r，且无特征值
good-in-copy :
  ∀ r → r fzero fzero ≡ T₀ → GoodPair I₃ r →
  Σ (Fin 144 × Trip3)
    (λ (k , s) → no-eigᵐ (span-par (repOf k) (repOf² k) s) ≡ true ×
                 ∀ p q → span-par (repOf k) (repOf² k) s p q ≡ r p q)
good-in-copy r r00 g = ((k , s) , hno , es)
  where
  h : noEig (r fzero fzero) (r fzero (fsuc fzero)) (r fzero (fsuc (fsuc fzero)))
          (r (fsuc fzero) fzero) (r (fsuc fzero) (fsuc fzero)) (r (fsuc fzero) (fsuc (fsuc fzero)))
          (r (fsuc (fsuc fzero)) fzero) (r (fsuc (fsuc fzero)) (fsuc fzero))
          (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ≡ true
  h = good-00→noEig r r00 g

  -- N 就是 r 按 mk 装回去的写法（与 genN (r 的 9 个坐标) 逐位相同）
  N = mk-of r
  N2 = genN² (r fzero fzero) (r fzero (fsuc fzero)) (r fzero (fsuc (fsuc fzero)))
      (r (fsuc fzero) fzero) (r (fsuc fzero) (fsuc fzero)) (r (fsuc fzero) (fsuc (fsuc fzero)))
      (r (fsuc (fsuc fzero)) fzero) (r (fsuc (fsuc fzero)) (fsuc fzero)) (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

  cl = copies-classify (r fzero fzero) (r fzero (fsuc fzero)) (r fzero (fsuc (fsuc fzero)))
          (r (fsuc fzero) fzero) (r (fsuc fzero) (fsuc fzero)) (r (fsuc fzero) (fsuc (fsuc fzero)))
          (r (fsuc (fsuc fzero)) fzero) (r (fsuc (fsuc fzero)) (fsuc fzero)) (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))
          h
  k = proj₁ cl

  -- N 自己是 S(N) 的成员（参数 (0 , 1 , 0)），分类定理把它搬到 S(repOf k) 里
  inN : InSpan (repOf k) (repOf² k) N
  inN = proj₁ (proj₂ cl N)
          (InSpan-elem-cong N N2 (span-par N N2 (T₀ , T₁ , T₀)) N (span-par-₀₁₀ N N2)
             (span-par-self N N2 (T₀ , T₁ , T₀)))

  -- 装回 mk 的写法与 r 逐位相同（mk-η）
  eqN : ∀ p q → N p q ≡ r p q
  eqN p q = mk-η r p q

  inr : InSpan (repOf k) (repOf² k) r
  inr = InSpan-elem-cong (repOf k) (repOf² k) N r eqN inN

  out = InSpan→In-S (repOf k) (repOf² k) r inr
  s = proj₁ out
  es = proj₂ out
  hno : no-eigᵐ (span-par (repOf k) (repOf² k) s) ≡ true
  hno = trans (no-eigᵐ-cong (span-par (repOf k) (repOf² k) s) N (λ p q → trans (es p q) (sym (mk-η r p q)))) h

------------------------------------------------------------------------
-- §4 归一化：按首个非零分量整体数乘
------------------------------------------------------------------------

-- 首个非零分量为零 ⇒ 9 个坐标全为零
coords₉-all0 : ∀ M → firstNonZero (coords₉ M) ≡ T₀ → ∀ p q → M p q ≡ T₀
coords₉-all0 M hz fzero fzero = fnz∈ (coords₉ M) (M fzero fzero) hz (here refl)
coords₉-all0 M hz fzero (fsuc fzero) = fnz∈ (coords₉ M) (M fzero (fsuc fzero)) hz (there (here refl))
coords₉-all0 M hz fzero (fsuc (fsuc fzero)) =
  fnz∈ (coords₉ M) (M fzero (fsuc (fsuc fzero))) hz (there (there (here refl)))
coords₉-all0 M hz (fsuc fzero) fzero =
  fnz∈ (coords₉ M) (M (fsuc fzero) fzero) hz (there (there (there (here refl))))
coords₉-all0 M hz (fsuc fzero) (fsuc fzero) =
  fnz∈ (coords₉ M) (M (fsuc fzero) (fsuc fzero)) hz (there (there (there (there (here refl)))))
coords₉-all0 M hz (fsuc fzero) (fsuc (fsuc fzero)) =
  fnz∈ (coords₉ M) (M (fsuc fzero) (fsuc (fsuc fzero))) hz (there (there (there (there (there (here refl))))))
coords₉-all0 M hz (fsuc (fsuc fzero)) fzero =
  fnz∈ (coords₉ M) (M (fsuc (fsuc fzero)) fzero) hz
    (there (there (there (there (there (there (here refl)))))))
coords₉-all0 M hz (fsuc (fsuc fzero)) (fsuc fzero) =
  fnz∈ (coords₉ M) (M (fsuc (fsuc fzero)) (fsuc fzero)) hz
    (there (there (there (there (there (there (there (here refl))))))))
coords₉-all0 M hz (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) =
  fnz∈ (coords₉ M) (M (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) hz
    (there (there (there (there (there (there (there (there (here refl)))))))))

-- ★ 行列式不为零 ⇒ 首个非零分量不为零
det≠0→fnz≠0 : ∀ M → det₃ M ≢ T₀ → firstNonZero (coords₉ M) ≢ T₀
det≠0→fnz≠0 M d hz = d (trans (det₃-ext (coords₉-all0 M hz)) det₃-zero)
  where
  -- det₃ (λ p q → T₀) ≡ T₀：零矩阵的行列式由内核直接算出
  det₃-zero : det₃ (λ p q → T₀) ≡ T₀
  det₃-zero = refl

-- ★ 按首个非零分量的逆整体数乘后归一化（只要 c·f = 1）
nrm?-scale : ∀ M c → c ⊗ (firstNonZero (coords₉ M)) ≡ T₁ → nrm? (λ φ ψ → c ⊗ (M φ ψ)) ≡ true
nrm?-scale M c hc =
  trans (cong isOne (trans (cong firstNonZero (coords₉-scale c M)) (fnz⊗ c (coords₉ M))))
        (trans (cong isOne hc) refl)

-- 非零元的逆仍非零（trit-inv 在三个取值上都是恒等）
trit-inv≠0 : ∀ f → f ≢ T₀ → trit-inv f ≢ T₀
trit-inv≠0 T₀ f≠0 = ⊥-elim (f≠0 refl)
trit-inv≠0 T₁ f≠0 = λ ()
trit-inv≠0 T₂ f≠0 = λ ()

-- det₃(c·I) ≠ 0（c ≠ 0）
--   c = 2 时 det₃ (2·I) 由内核算出是 T₂，与 T₀ 无解，所以直接用空模式
det-scaleI : ∀ c → c ≢ T₀ → det₃ (scaleI c) ≢ T₀
det-scaleI T₀ c≠0 = ⊥-elim (c≠0 refl)
det-scaleI T₁ c≠0 hz = T₁≢T₀ (trans (sym si₁) hz)
  where
  -- 1·I 逐位是 I，所以 det₃ (1·I) = det₃ I₃ = 1
  si₁ : det₃ (scaleI T₁) ≡ T₁
  si₁ = trans (det₃-ext (λ p q → ⊗-identityˡ (I₃ p q))) det₃-I₃
det-scaleI T₂ c≠0 = λ ()

-- ★ 可逆矩阵被非零数整体数乘后仍可逆
--   写成 (c·I)·M，用乘积的可逆性；不需要行列式的齐次性
det₃-scale : ∀ c M → c ≢ T₀ → det₃ M ≢ T₀ → det₃ (λ φ ψ → c ⊗ (M φ ψ)) ≢ T₀
det₃-scale c M c≠0 dM hz =
  mm₃-det-closed (scaleI c) M (det-scaleI c c≠0) dM si
  where
  -- 签名里不要写「裸 λ 再应用」(λ φ ψ → …) p q：在 where 的签名里会留下未解的元变量，直接写展开式
  point : ∀ p q → mm₃ (scaleI c) M p q ≡ c ⊗ (M p q)
  point p q = trans (mm₃-scaleˡ c I₃ M p q) (cong (λ w → c ⊗ w) (mm₃-identityˡ M p q))

  si : det₃ (mm₃ (scaleI c) M) ≡ T₀
  si = trans (det₃-ext point) hz

------------------------------------------------------------------------
-- §5 满射
------------------------------------------------------------------------

-- 满射的主体：规范代表元 r、它在表里的位置都已取好；k 与参数 (x , y , z) 由模式匹配得到
--   （不能对 Σ 型的结果用 with：实测内核失控，只做第一处 with 的探针 42 秒耗尽 4 GB 堆；
--   with 一个小项、或把结果放进 where，都是 9 秒通过。改成把 Σ 当显式参数、按模式匹配。）
surj-body : ∀ U V → det₃ U ≢ T₀ → ∀ r → SamePlane U V U (mm₃ U r) →
  Σ (Fin 144 × Trip3)
    (λ (k , s) → no-eigᵐ (span-par (repOf k) (repOf² k) s) ≡ true ×
                 ∀ p q → span-par (repOf k) (repOf² k) s p q ≡ r p q) →
  Σ (Fin 144 × Mat₃)
    (λ (k , Y) → det₃ Y ≢ T₀ × nrm? Y ≡ true ×
                 SamePlane U V (mm₃ Y I₃) (mm₃ Y (repOf k)))
surj-body U V detU r XUr ((k , x , y , z) , hno , er) = ((k , Y) , detY , nrmY , final)
  where
  -- ③ 同一份里过 I 的平面在同一个轨道里：span{Z , Z·R} = span{I, N} = span{I, r}
  R = repOf k
  N = span-par R (repOf² k) (x , y , z)
  so = same-orbit k x y z hno
  Z = proj₁ so
  ZR = mm₃ Z R

  NR : SamePlane I₃ N I₃ r
  NR = SamePlane-gen-eq₂ I₃ N I₃ r (λ p q → refl) er

  sameZr : SamePlane Z ZR I₃ r
  sameZr = SamePlane-trans Z ZR I₃ N I₃ r (proj₂ (proj₂ so)) NR

  -- ④ 左乘 U 搬过去：span{U , U·r} = span{U·Z , U·(Z·R)} = span{W , W·R}
  -- 搬运引理要的是「从过 I 的平面到 Z 那一侧」的方向，所以先对称一下
  act1 : SamePlane (mm₃ U I₃) (mm₃ U r) (mm₃ U Z) (mm₃ U ZR)
  act1 = SamePlane-act U I₃ r Z ZR detU (SamePlane-sym Z ZR I₃ r sameZr)

  left : SamePlane U (mm₃ U r) (mm₃ U I₃) (mm₃ U r)
  left = SamePlane-gen-eq₂ U (mm₃ U r) (mm₃ U I₃) (mm₃ U r)
           (λ p q → sym (mm₃-identityʳ U p q)) (λ p q → refl)

  W = mm₃ U Z
  WR = mm₃ W R

  -- U·(Z·R) = (U·Z)·R
  right : SamePlane (mm₃ U Z) (mm₃ U ZR) W WR
  right = SamePlane-gen-eq₂ (mm₃ U Z) (mm₃ U ZR) W WR (λ p q → refl)
            (λ p q → sym (mm₃-assoc U Z R p q))

  sameW : SamePlane U V W WR
  sameW = SamePlane-trans U V U (mm₃ U r) W WR XUr
            (SamePlane-trans U (mm₃ U r) (mm₃ U I₃) (mm₃ U r) W WR left
               (SamePlane-trans (mm₃ U I₃) (mm₃ U r) (mm₃ U Z) (mm₃ U ZR) W WR act1 right))

  detW : det₃ W ≢ T₀
  detW = mm₃-det-closed U Z detU (proj₁ (proj₂ so))

  -- ⑤ 归一化：按 W 的首个非零分量 f 的逆整体数乘
  f = firstNonZero (coords₉ W)
  c = trit-inv f
  Y : Mat₃
  Y = λ φ ψ → c ⊗ (W φ ψ)

  f≠0 : f ≢ T₀
  f≠0 = det≠0→fnz≠0 W detW
  c≠0 : c ≢ T₀
  c≠0 = trit-inv≠0 f f≠0

  nrmY : nrm? Y ≡ true
  nrmY = nrm?-scale W c (trit-inv-cancel f f≠0)

  detY : det₃ Y ≢ T₀
  detY = det₃-scale c W c≠0 detW

  -- W 与 W·R 分别逐位是 W·I 与 W·R；这不是「生成元逐点相等」而是把已有证明的两个生成元换成等式的另一端，
  -- 所以要用 SamePlane-trans 串，不能直接套 SamePlane-gen-eq₂（U 与 W·I 不逐点相等）
  genW : SamePlane W WR (mm₃ W I₃) (mm₃ W R)
  genW = SamePlane-gen-eq₂ W WR (mm₃ W I₃) (mm₃ W R)
           (λ p q → sym (mm₃-identityʳ W p q)) (λ p q → refl)

  pre : SamePlane U V (mm₃ W I₃) (mm₃ W R)
  pre = SamePlane-trans U V W WR (mm₃ W I₃) (mm₃ W R) sameW genW

  final : SamePlane U V (mm₃ Y I₃) (mm₃ Y R)
  final = SamePlane-trans U V (mm₃ W I₃) (mm₃ W R) (mm₃ Y I₃) (mm₃ Y R) pre
            (samePlane-act-scale c W R c≠0)

-- ★★ 每一个全可逆的二维平面都是某个 Y·span{I, repOf k}：Y 可逆、归一化，k 在表里
orbit-surj : ∀ U V → GoodPair U V →
  Σ (Fin 144 × Mat₃)
    (λ (k , Y) → det₃ Y ≢ T₀ × nrm? Y ≡ true ×
                 SamePlane U V (mm₃ Y I₃) (mm₃ Y (repOf k)))
orbit-surj U V g = surj-body U V detU r XUr (good-in-copy r r00 rg)
  where
  -- ① 平面的第一个生成元 U 可逆；过 U 的平面 = U·span{I, r}，r 是规范代表元
  detU : det₃ U ≢ T₀
  detU = GoodPair-U-inv U V g

  tr = through-X-ex U V U g detU (InPl-U U V)
  r = proj₁ tr
  r00 : r fzero fzero ≡ T₀
  r00 = canonRepᵐ-00 r (proj₁ (proj₂ tr))
  rg : GoodPair I₃ r
  rg = proj₁ (proj₂ (proj₂ tr))
  XUr : SamePlane U V U (mm₃ U r)
  XUr = proj₂ (proj₂ (proj₂ tr))
