{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.PlaneOrbits27
-- 好平面在左乘 GL₃(F₃) 下的轨道：计数路线「808,704 = 144 × 5,616」的前三块（稳定化子里只有纯量矩阵；
-- 同一个代表元下归一化的 Y 由平面唯一确定；不同代表元给出的平面不在同一个轨道里），
-- 以及第四块「同一份里过 I 的平面在同一个轨道里」目前只做了代数核心（§7）。
--
-- 数学背景：对 r 与 N2 = r·r，若 (x , y , z) ↦ x·I + y·r + z·r² 是单射（span-distinct? r N2 为 true，
--   单射是 F27SpanEq.span-par-inj），那么过 I 的平面 P = span{I, r} 里的矩阵 Z 若满足
--   Z ∈ P 且 Z·r ∈ P，Z 只能是纯量矩阵：Z = x·I + y·r，Z·r = x·r + y·r² 也要落在 span{I, r} 里，
--   而 r² 不在其中，所以 y = 0。
--   [直觉·未验证：这就是「左乘 GL₃ 下过 I 的好平面的稳定化子只有纯量矩阵」——稳定化子里的 Z 满足
--    Z·P = P，于是 Z = Z·I ∈ P、Z·r ∈ P；这一步包装与「Z 可逆」的用法本模块没写。
--    Python 全枚举读数见 engineering/kernel_checks/probe-27-bridge/planes_orbits.py：
--    576 个过 I 的二维全可逆平面的稳定化子都恰为 2。]
--
-- 本模块证明的定理：
--   ★ stab-scalar     r、N2 满足 span-distinct? r N2 ≡ true 且 r·r = N2 时，
--                     Z ∈ span{I, r} 且 Z·r ∈ span{I, r} ⇒ Z 逐位等于某个 c·I
--   ★ stab-scalar-rep 表里 144 个代表元 repOf k 的版本
--   ★ nrm-scale→one  归一化矩阵（9 个坐标里首个非零分量为 1）整体乘 c 之后若仍归一化，则 c = 1
--   ★ nrm-orbit-inj  P = span{I, r}（同上前提）：Y 归一化、Y′ 可逆且归一化时，
--                     span{Y·I, Y·r} = span{Y′·I, Y′·r} ⇒ Y 逐位等于 Y′
--                     （两条都不以 Y 可逆为前提；nrm-orbit-inj 只要求 Y′ 可逆）
--   ★ SamePlane-scale₂     span{U, V} = span{c·U, c·V}（c ≠ 0）
--   ★ samePlane-act-scale  Y 整体乘 c（c ≠ 0）后左乘给出的平面不变
--   ★ orbit-rep-inj   不同代表元给出的平面不在同一个轨道里：Y′ 可逆时
--                     span{Y·I, Y·repOf k} = span{Y′·I, Y′·repOf k′} ⇒ k = k′
--   ★★ orbit-inj      合起来：(k, Y) ↦ Y·span{I, repOf k} 在「Y、Y′ 归一化，Y′ 可逆」上是单射
--                     （k = k′ 且 Y 逐位等于 Y′）
--   ★ ZR-eq           R³ = c₀·I + c₁·R + c₂·R²、N = y·R + z·R² 时，Z = x′·I + z·N 满足 Z·R = a·I + b·N
--                     （x′ = y² + y·z·c₂ − z²·c₁，a = z²·c₀，b = y + z·c₂；逐位等式）
--   ★ copy-ZR         表里一份的版本：N = span-par (repOf k) (repOf² k) (T₀ , y , z)，c 取自 F27Reps.tb
--
-- 与计数路线的关系 [未验证·路线推测]：双射是 (k, Y) ∈ Fin 144 × Nrm ↦ Y·span{I, repOf k}
--   （Nrm = 归一化的可逆矩阵）。orbit-inj 是它的单射一半（陈述里不要求 Y 可逆，只要求 Y′ 可逆）；
--   samePlane-act-scale 是「轨道里每个平面都能换成归一化的 Y」预计要用的一步。
--   还没做的：满射（注意 reps-completeᵖ 给的是「repOf k 是 r 所在那一份的代表元」，不是「r = repOf k」；
--   每份里过 I 的好平面有 4 个，所以要先证「同一份里过 I 的平面在同一个轨道里」——copy-ZR 是它的代数核心，
--   还差 Z 非纯量且可逆、(Z , Z·R) 是平面的一组基、带 x 的生成元的平移三步
--   [未验证·路线推测]，读数见 engineering/kernel_checks/probe-27-bridge/copy_orbits.py）；
--   Nrm 的个数；最终的双射与 144 × 5,616 ≡ 808,704。
--   Python 全枚举的读数见 engineering/kernel_checks/probe-27-bridge/orbits_inj.py（104.9 秒）：
--   归一化的可逆矩阵 5,616 个，对 576 个过 I 的好平面，归一化 Y 给出的平面恰 5,616 个且两两不同。
--
-- 复用（不重写）：线性律 F27MulLin（mm₃-cong、mm₃-scaleˡ、mm₃-scaleʳ、mm₃-addˡ）、单位律与结合律
--   Mat3Ring（mm₃-identityˡ / ʳ、mm₃-assoc、det-minv≠0）、左乘可逆矩阵的搬运 PlaneTransport27
--   （act-inv、act-invʳ、lin₂-gen-eq、SamePlane-act、SamePlane-gen-eq₂）、参数化单射 F27SpanEq.span-par-inj、
--   表的逐项读法 F27Reps（reps-distinctᵖ / reps-sqᵖ）、一份 F₂₇ 的封闭性 F27Reps（reps-mul-closed、
--   reps-mul-comm、reps-mul-inv）、分类与分离 F27Reps.copies-sep、成员关系的读法 F27Span（InSpan、
--   in-span?→InSpan-at）与 F27Reps.InSpan-elem-cong、F27Span.all-trip-∈ / mat≡ᵇ-true、
--   MatrixEnum27 的 firstNonZero / isOne 与 PlaneCanon27 的 fnz⊗ / isOne→T₁、平面语言 PlaneCanon27、
--   T₁≢T₀（RingTheory/ExactSequence）。计数不在本模块。

module Sovereign.Logic.PlaneOrbits27 where

open import Data.Bool using (Bool; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.List using (List; []; _∷_; map)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; cong₂; subst)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-identityˡ; negate)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open import Sovereign.Algebra.RingTheory.ExactSequence using (T₁≢T₀)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.F27Copies using (Trip3; all-trip; span-par; span-distinct?; mat≡ᵇ)
open import Sovereign.Logic.F27Span using (all-trip-∈; mat≡ᵇ-true; InSpan; in-span?→InSpan-at)
open import Sovereign.Logic.F27MulLin using (mm₃-cong; mm₃-scaleˡ; mm₃-scaleʳ; mm₃-addˡ)
open import Sovereign.Logic.F27SpanEq using (span-par-inj)
open import Sovereign.Logic.Mat3Ring
  using (mm₃-assoc; mm₃-identityˡ; mm₃-identityʳ; det-minv≠0; minv)
open import Sovereign.Logic.F27Reps
  using (repOf; repOf²; reps-sqᵖ; reps-distinctᵖ; reps-mul-closed; reps-mul-comm; reps-mul-inv;
         copies-sep; InSpan-elem-cong; tb; tb-eq)
open import Sovereign.Logic.MatrixEnum27 using (firstNonZero; isOne)
open import Sovereign.Logic.PlaneCanon27
  using (lin₂; InPl; InPl-U; InPl-V; SamePlane; SamePlane-sym; SamePlane-trans; fnz⊗; isOne→T₁)
open import Sovereign.Logic.PlaneTransport27
  using (act-inv; act-invʳ; lin₂-gen-eq; SamePlane-act; SamePlane-gen-eq₂)

open TritSolver
  using (_:=_; _:+_; _:*_; :-_)
  renaming (con to conₜ)

------------------------------------------------------------------------
-- §1 环恒等式（写之前先在 GF(3) 上全枚举核过：3³、3⁴、3² 组）
------------------------------------------------------------------------

-- a ⊕ (b ⊕ 0·c) = a ⊕ b
span-par-tail-0 : ∀ a b c → a ⊕ (b ⊕ (T₀ ⊗ c)) ≡ a ⊕ b
span-par-tail-0 a b c =
  TritSolver.solve 3 (λ α β γ → α :+ (β :+ (conₜ T₀ :* γ)) := α :+ β) refl a b c

-- 0·d ⊕ (a ⊕ b) = a ⊕ b
span-par-head-0 : ∀ d a b → (T₀ ⊗ d) ⊕ (a ⊕ b) ≡ a ⊕ b
span-par-head-0 d a b =
  TritSolver.solve 3 (λ δ α β → (conₜ T₀ :* δ) :+ (α :+ β) := α :+ β) refl d a b

-- a ⊕ 0·b = a
⊕-0⊗ʳ : ∀ a b → a ⊕ (T₀ ⊗ b) ≡ a
⊕-0⊗ʳ a b = TritSolver.solve 2 (λ α β → α :+ (conₜ T₀ :* β) := α) refl a b

------------------------------------------------------------------------
-- §2 稳定化子里只有纯量矩阵
------------------------------------------------------------------------

-- ★ Z = x·I + y·r 落在平面里，且 Z·r = x·r + y·r² 也落在平面里 ⇒ Z 是纯量矩阵
--   系数全部显式给出：where 块看不到模式里的 x、y、u、v、eZ、eZr
stab-scalar′ : ∀ r N2 Z → span-distinct? r N2 ≡ true → (∀ p q → mm₃ r r p q ≡ N2 p q) →
               ∀ x y u v → (∀ p q → lin₂ x y I₃ r p q ≡ Z p q) →
               (∀ p q → lin₂ u v I₃ r p q ≡ mm₃ Z r p q) →
               Σ Trit (λ c → ∀ p q → Z p q ≡ (c ⊗ I₃ p q))
stab-scalar′ r N2 Z dist sq x y u v eZ eZr = x , out
  where
  -- Z·r = x·r + y·r²
  Zr : ∀ p q → mm₃ Z r p q ≡ (x ⊗ (r p q)) ⊕ (y ⊗ (N2 p q))
  Zr p q =
    trans (mm₃-cong Z (λ φ ψ → (x ⊗ (I₃ φ ψ)) ⊕ (y ⊗ (r φ ψ))) r r p q
                  (λ φ ψ → sym (eZ φ ψ)) (λ φ ψ → refl))
         (trans (mm₃-addˡ (λ φ ψ → x ⊗ (I₃ φ ψ)) (λ φ ψ → y ⊗ (r φ ψ)) r p q)
               (cong₂ _⊕_ (trans (mm₃-scaleˡ x I₃ r p q)
                                 (cong (λ z → x ⊗ z) (mm₃-identityˡ r p q)))
                          (trans (mm₃-scaleˡ y r r p q)
                                 (cong (λ z → y ⊗ z) (sq p q)))))

  -- 于是 u·I + v·r = x·r + y·r²，写成参数化的形式
  eq : ∀ p q → span-par r N2 (u , v , T₀) p q ≡ span-par r N2 (T₀ , x , y) p q
  eq p q =
    trans (span-par-tail-0 (u ⊗ (I₃ p q)) (v ⊗ (r p q)) (N2 p q))
         (trans (eZr p q)
               (trans (Zr p q)
                      (sym (span-par-head-0 (I₃ p q) (x ⊗ (r p q)) (y ⊗ (N2 p q))))))

  -- 由 (I , r , r²) 线性无关：(u , v , 0) = (0 , x , y)，特别地 y = 0
  par : (u , v , T₀) ≡ (T₀ , x , y)
  par = span-par-inj r N2 dist (u , v , T₀) (T₀ , x , y) (all-trip-∈ u v T₀) (all-trip-∈ T₀ x y) eq

  y0 : y ≡ T₀
  y0 = sym (cong (λ t → proj₂ (proj₂ t)) par)

  out : ∀ p q → Z p q ≡ (x ⊗ (I₃ p q))
  out p q =
    trans (sym (eZ p q))
         (trans (cong (λ z → (x ⊗ (I₃ p q)) ⊕ (z ⊗ (r p q))) y0)
               (⊕-0⊗ʳ (x ⊗ (I₃ p q)) (r p q)))

-- ★ 平面语言：Z 在过 I 的平面 span{I, r} 里，Z·r 也在 ⇒ Z 是纯量矩阵
stab-scalar : ∀ r N2 Z → span-distinct? r N2 ≡ true → (∀ p q → mm₃ r r p q ≡ N2 p q) →
              InPl I₃ r Z → InPl I₃ r (mm₃ Z r) → Σ Trit (λ c → ∀ p q → Z p q ≡ (c ⊗ I₃ p q))
stab-scalar r N2 Z dist sq ((x , y) , eZ) ((u , v) , eZr) =
  stab-scalar′ r N2 Z dist sq x y u v eZ eZr

-- ★ 表里 144 个代表元的版本
stab-scalar-rep : ∀ k Z → InPl I₃ (repOf k) Z → InPl I₃ (repOf k) (mm₃ Z (repOf k)) →
                  Σ Trit (λ c → ∀ p q → Z p q ≡ (c ⊗ I₃ p q))
stab-scalar-rep k Z z-in zr-in =
  stab-scalar (repOf k) (repOf² k) Z (reps-distinctᵖ k)
    (mat≡ᵇ-true (mm₃ (repOf k) (repOf k)) (repOf² k) (reps-sqᵖ k)) z-in zr-in

------------------------------------------------------------------------
-- §3 归一化矩阵：数乘之后仍归一化，倍数只能是 1
------------------------------------------------------------------------

-- 9 个坐标，按行读
coords₉ : Mat₃ → List Trit
coords₉ M =
  (M fzero fzero) ∷ (M fzero (fsuc fzero)) ∷ (M fzero (fsuc (fsuc fzero))) ∷
  (M (fsuc fzero) fzero) ∷ (M (fsuc fzero) (fsuc fzero)) ∷ (M (fsuc fzero) (fsuc (fsuc fzero))) ∷
  (M (fsuc (fsuc fzero)) fzero) ∷ (M (fsuc (fsuc fzero)) (fsuc fzero)) ∷
  (M (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ∷ []

-- 归一化：9 个坐标里首个非零分量为 1（零矩阵不算）
nrm? : Mat₃ → Bool
nrm? M = isOne (firstNonZero (coords₉ M))

-- 数乘：9 个坐标逐个数乘
coords₉-scale : ∀ c M → coords₉ (λ φ ψ → c ⊗ (M φ ψ)) ≡ map (λ x → c ⊗ x) (coords₉ M)
coords₉-scale c M =
  cong₂ _∷_ refl
  (cong₂ _∷_ refl
  (cong₂ _∷_ refl
  (cong₂ _∷_ refl
  (cong₂ _∷_ refl
  (cong₂ _∷_ refl
  (cong₂ _∷_ refl
  (cong₂ _∷_ refl
  (cong₂ _∷_ refl refl))))))))

-- 归一化只看逐位相等
coords₉-cong : ∀ M N → (∀ p q → M p q ≡ N p q) → coords₉ M ≡ coords₉ N
coords₉-cong M N h =
  cong₂ _∷_ (h fzero fzero)
  (cong₂ _∷_ (h fzero (fsuc fzero))
  (cong₂ _∷_ (h fzero (fsuc (fsuc fzero)))
  (cong₂ _∷_ (h (fsuc fzero) fzero)
  (cong₂ _∷_ (h (fsuc fzero) (fsuc fzero))
  (cong₂ _∷_ (h (fsuc fzero) (fsuc (fsuc fzero)))
  (cong₂ _∷_ (h (fsuc (fsuc fzero)) fzero)
  (cong₂ _∷_ (h (fsuc (fsuc fzero)) (fsuc fzero))
  (cong₂ _∷_ (h (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) refl))))))))

nrm-cong : ∀ M N → (∀ p q → M p q ≡ N p q) → nrm? M ≡ nrm? N
nrm-cong M N h = cong (λ l → isOne (firstNonZero l)) (coords₉-cong M N h)

-- 归一化矩阵的首个非零分量是 1
nrm→fnz : ∀ M → nrm? M ≡ true → firstNonZero (coords₉ M) ≡ T₁
nrm→fnz M h = isOne→T₁ (firstNonZero (coords₉ M)) h

-- isOne (c ⊗ 1) 为 true ⇒ c = 1
isOne-⊗T₁ : ∀ c → isOne (c ⊗ T₁) ≡ true → c ≡ T₁
isOne-⊗T₁ T₁ h = refl
isOne-⊗T₁ T₀ ()
isOne-⊗T₁ T₂ ()

-- ★ 归一化矩阵的数乘若仍归一化，倍数只能是 1
nrm-scale→one : ∀ c M → nrm? M ≡ true → nrm? (λ φ ψ → c ⊗ (M φ ψ)) ≡ true → c ≡ T₁
nrm-scale→one c M hM h =
  isOne-⊗T₁ c
    (trans (cong isOne (sym scaled-fnz))
          h)
  where
  -- 数乘之后的首个非零分量 = c ⊗ 1
  scaled-fnz : firstNonZero (coords₉ (λ φ ψ → c ⊗ (M φ ψ))) ≡ c ⊗ T₁
  scaled-fnz =
    trans (cong firstNonZero (coords₉-scale c M))
         (trans (fnz⊗ c (coords₉ M))
                (cong (λ z → c ⊗ z) (nrm→fnz M hM)))

-- Y·(c·I) = c·Y
mm₃-scalarʳ : ∀ Y c p q → mm₃ Y (λ φ ψ → c ⊗ (I₃ φ ψ)) p q ≡ c ⊗ (Y p q)
mm₃-scalarʳ Y c p q =
  trans (mm₃-scaleʳ c Y I₃ p q) (cong (λ z → c ⊗ z) (mm₃-identityʳ Y p q))

------------------------------------------------------------------------
-- §4 同一个代表元下，归一化的可逆矩阵由它给出的平面唯一确定
------------------------------------------------------------------------

-- ★ 左乘 Y′⁻¹：Y·span{I, r} 与 Y′·span{I, r′} 是同一个平面 ⇒ Z·span{I, r} = span{I, r′}（Z = Y′⁻¹·Y）
--   nrm-orbit-inj 与 orbit-rep-inj 共用
pull-same : ∀ Y Y′ r r′ → det₃ Y′ ≢ T₀ →
            SamePlane (mm₃ Y I₃) (mm₃ Y r) (mm₃ Y′ I₃) (mm₃ Y′ r′) →
            SamePlane (mm₃ (minv Y′) Y) (mm₃ (mm₃ (minv Y′) Y) r) I₃ r′
pull-same Y Y′ r r′ ne′ hyp =
  SamePlane-trans Z (mm₃ Z r) (mm₃ W (mm₃ Y I₃)) (mm₃ W (mm₃ Y r)) I₃ r′
    (SamePlane-sym (mm₃ W (mm₃ Y I₃)) (mm₃ W (mm₃ Y r)) Z (mm₃ Z r)
       (SamePlane-gen-eq₂ (mm₃ W (mm₃ Y I₃)) (mm₃ W (mm₃ Y r)) Z (mm₃ Z r) eA eB))
    (SamePlane-trans (mm₃ W (mm₃ Y I₃)) (mm₃ W (mm₃ Y r)) (mm₃ W (mm₃ Y′ I₃)) (mm₃ W (mm₃ Y′ r′)) I₃ r′
       (SamePlane-act W (mm₃ Y I₃) (mm₃ Y r) (mm₃ Y′ I₃) (mm₃ Y′ r′) (det-minv≠0 Y′ ne′) hyp)
       (SamePlane-gen-eq₂ (mm₃ W (mm₃ Y′ I₃)) (mm₃ W (mm₃ Y′ r′)) I₃ r′
          (act-inv Y′ I₃ ne′) (act-inv Y′ r′ ne′)))
  where
  W = minv Y′
  Z = mm₃ W Y

  eA : ∀ φ ψ → mm₃ W (mm₃ Y I₃) φ ψ ≡ Z φ ψ
  eA φ ψ = mm₃-cong W W (mm₃ Y I₃) Y φ ψ (λ u v → refl) (λ u v → mm₃-identityʳ Y u v)

  eB : ∀ φ ψ → mm₃ W (mm₃ Y r) φ ψ ≡ mm₃ Z r φ ψ
  eB φ ψ = sym (mm₃-assoc W Y r φ ψ)

-- ★ Y·P = Y′·P（P = span{I, r}），Y 归一化、Y′ 可逆且归一化 ⇒ Y ≡ Y′
--   做法：Z = Y′⁻¹·Y 保持 P，由 stab-scalar 得 Z = c·I，于是 Y = c·Y′；归一化迫使 c = 1
nrm-orbit-inj : ∀ r N2 → span-distinct? r N2 ≡ true → (∀ p q → mm₃ r r p q ≡ N2 p q) →
                ∀ Y Y′ → det₃ Y′ ≢ T₀ → nrm? Y ≡ true → nrm? Y′ ≡ true →
                SamePlane (mm₃ Y I₃) (mm₃ Y r) (mm₃ Y′ I₃) (mm₃ Y′ r) →
                ∀ p q → Y p q ≡ Y′ p q
nrm-orbit-inj r N2 dist sq Y Y′ ne′ hY hY′ hyp p q = final
  where
  Z = mm₃ (minv Y′) Y

  -- 左乘 Y′⁻¹：Z·span{I, r} = span{I, r}
  same : SamePlane Z (mm₃ Z r) I₃ r
  same = pull-same Y Y′ r r ne′ hyp

  -- Z 与 Z·r 都在 P 里，于是 Z 是纯量矩阵 Z = c·I
  z-in : InPl I₃ r Z
  z-in = proj₁ same Z (InPl-U Z (mm₃ Z r))

  zr-in : InPl I₃ r (mm₃ Z r)
  zr-in = proj₁ same (mm₃ Z r) (InPl-V Z (mm₃ Z r))

  c = proj₁ (stab-scalar r N2 Z dist sq z-in zr-in)

  hc : ∀ φ ψ → Z φ ψ ≡ (c ⊗ I₃ φ ψ)
  hc = proj₂ (stab-scalar r N2 Z dist sq z-in zr-in)

  -- Y = Y′·Z = c·Y′
  Yscale : ∀ φ ψ → Y φ ψ ≡ c ⊗ (Y′ φ ψ)
  Yscale φ ψ =
    trans (sym (act-invʳ Y′ Y ne′ φ ψ))
         (trans (mm₃-cong Y′ Y′ Z (λ u v → c ⊗ (I₃ u v)) φ ψ (λ u v → refl) hc)
               (mm₃-scalarʳ Y′ c φ ψ))

  -- 两边都归一化 ⇒ c = 1
  nrm-cY′ : nrm? (λ φ ψ → c ⊗ (Y′ φ ψ)) ≡ true
  nrm-cY′ = trans (sym (nrm-cong Y (λ φ ψ → c ⊗ (Y′ φ ψ)) Yscale)) hY

  c1 : c ≡ T₁
  c1 = nrm-scale→one c Y′ hY′ nrm-cY′

  final : Y p q ≡ Y′ p q
  final = trans (Yscale p q) (trans (cong (λ z → z ⊗ (Y′ p q)) c1) (⊗-identityˡ (Y′ p q)))

------------------------------------------------------------------------
-- §5 两个生成元同乘 c（c ≠ 0），平面不变
------------------------------------------------------------------------

-- (c·a)·(c·u) ⊕ (c·b)·(c·v) = a·u ⊕ b·v（c = 1、c = 2；写之前在 GF(3) 上各全枚举 81 组；
--   c = 0 时不成立，所以 T₀ 子句只能走 absurd）。生成元与参数同乘 c，线性组合不变
lin₂-scale : ∀ c U V → c ≢ T₀ → ∀ a b p q →
             lin₂ (c ⊗ a) (c ⊗ b) (λ φ ψ → c ⊗ (U φ ψ)) (λ φ ψ → c ⊗ (V φ ψ)) p q ≡ lin₂ a b U V p q
lin₂-scale T₀ U V ne a b p q = ⊥-elim (ne refl)
lin₂-scale T₁ U V ne a b p q =
  TritSolver.solve 4 (λ α β ω θ → ((conₜ T₁ :* α) :* (conₜ T₁ :* ω)) :+ ((conₜ T₁ :* β) :* (conₜ T₁ :* θ)) := (α :* ω) :+ (β :* θ))
    refl a b (U p q) (V p q)
lin₂-scale T₂ U V ne a b p q =
  TritSolver.solve 4 (λ α β ω θ → ((conₜ T₂ :* α) :* (conₜ T₂ :* ω)) :+ ((conₜ T₂ :* β) :* (conₜ T₂ :* θ)) := (α :* ω) :+ (β :* θ))
    refl a b (U p q) (V p q)

-- a·(c·u) ⊕ b·(c·v) = (c·a)·u ⊕ (c·b)·v（对一切 c 成立；写之前在 GF(3) 上全枚举 243 组）
lin₂-scale′ : ∀ c U V a b p q →
              lin₂ a b (λ φ ψ → c ⊗ (U φ ψ)) (λ φ ψ → c ⊗ (V φ ψ)) p q ≡ lin₂ (c ⊗ a) (c ⊗ b) U V p q
lin₂-scale′ c U V a b p q =
  TritSolver.solve 5 (λ γ α β ω θ → (α :* (γ :* ω)) :+ (β :* (γ :* θ)) := ((γ :* α) :* ω) :+ ((γ :* β) :* θ))
    refl c a b (U p q) (V p q)

-- ★ span{U, V} = span{c·U, c·V}
--   PlaneCanon27.SamePlane-scale 只乘第二个生成元；这里两个一起乘
SamePlane-scale₂ : ∀ c U V → c ≢ T₀ → SamePlane U V (λ φ ψ → c ⊗ (U φ ψ)) (λ φ ψ → c ⊗ (V φ ψ))
SamePlane-scale₂ c U V ne = fwd , bwd
  where
  -- M = a·U + b·V = (c·a)·(c·U) + (c·b)·(c·V)
  fwd : ∀ M → InPl U V M → InPl (λ φ ψ → c ⊗ (U φ ψ)) (λ φ ψ → c ⊗ (V φ ψ)) M
  fwd M ((a , b) , e) = (c ⊗ a , c ⊗ b) , (λ p q → trans (lin₂-scale c U V ne a b p q) (e p q))

  -- M = a·(c·U) + b·(c·V) = (c·a)·U + (c·b)·V
  bwd : ∀ M → InPl (λ φ ψ → c ⊗ (U φ ψ)) (λ φ ψ → c ⊗ (V φ ψ)) M → InPl U V M
  bwd M ((a , b) , e) = (c ⊗ a , c ⊗ b) , (λ p q → trans (sym (lin₂-scale′ c U V a b p q)) (e p q))

-- ★ 把 Y 整体乘 c（c ≠ 0），左乘给出的平面不变：span{Y·I, Y·r} = span{(c·Y)·I, (c·Y)·r}
--   计数路线里「归一化的 Y 每个纯量陪集取一个」要用它；nrm-orbit-inj 的负控制用它给出「同一个平面」这条前提
samePlane-act-scale : ∀ c Y r → c ≢ T₀ →
                      SamePlane (mm₃ Y I₃) (mm₃ Y r) (mm₃ (λ φ ψ → c ⊗ (Y φ ψ)) I₃) (mm₃ (λ φ ψ → c ⊗ (Y φ ψ)) r)
samePlane-act-scale c Y r ne =
  SamePlane-trans (mm₃ Y I₃) (mm₃ Y r) (λ φ ψ → c ⊗ (mm₃ Y I₃ φ ψ)) (λ φ ψ → c ⊗ (mm₃ Y r φ ψ))
    (mm₃ (λ φ ψ → c ⊗ (Y φ ψ)) I₃) (mm₃ (λ φ ψ → c ⊗ (Y φ ψ)) r)
    (SamePlane-scale₂ c (mm₃ Y I₃) (mm₃ Y r) ne)
    (SamePlane-gen-eq₂ (λ φ ψ → c ⊗ (mm₃ Y I₃ φ ψ)) (λ φ ψ → c ⊗ (mm₃ Y r φ ψ))
      (mm₃ (λ φ ψ → c ⊗ (Y φ ψ)) I₃) (mm₃ (λ φ ψ → c ⊗ (Y φ ψ)) r)
      (λ p q → sym (mm₃-scaleˡ c Y I₃ p q)) (λ p q → sym (mm₃-scaleˡ c Y r p q)))

------------------------------------------------------------------------
-- §6 不同代表元给出的平面不在同一个轨道里
------------------------------------------------------------------------

-- a·i ⊕ (b·n ⊕ 0·u) = a·i ⊕ b·n（写之前在 GF(3) 上全枚举 243 组；照 span-par 与 lin₂ 的定义展开抄）：
--   过 I 的平面 span{I, N} 里的 a·I + b·N，按 span{N, N²} 读是参数 (a , b , T₀)
--   （我起初写成了 (T₀ , a , b)——那是 0·I + a·N + b·N²，被求解器的 refl 拦下）
span-par-lin₂ : ∀ N N2 a b p q → span-par N N2 (a , b , T₀) p q ≡ lin₂ a b I₃ N p q
span-par-lin₂ N N2 a b p q =
  TritSolver.solve 5 (λ α β ω ν θ → (α :* ω) :+ ((β :* ν) :+ (conₜ T₀ :* θ)) := (α :* ω) :+ (β :* ν))
    refl a b (I₃ p q) (N p q) (N2 p q)

-- ★ 过 I 的平面 span{I, N} 里的矩阵，都是 span{N, N²} 里的成员
inPl→InSpan : ∀ N N2 M → InPl I₃ N M → InSpan N N2 M
inPl→InSpan N N2 M ((a , b) , e) =
  in-span?→InSpan-at N N2 M a b T₀ (λ i j → trans (span-par-lin₂ N N2 a b i j) (e i j))

-- 零矩阵左乘：逐位是 T₀
zero-act : ∀ r p q → mm₃ (λ u v → T₀) r p q ≡ T₀
zero-act r p q = refl

-- 两个零矩阵的线性组合仍是零（a ⊗ T₀ 在 a 是变元时不归约，所以走求解器）
lin₂-zero : ∀ a b p q → lin₂ a b (λ u v → T₀) (λ u v → T₀) p q ≡ T₀
lin₂-zero a b p q =
  TritSolver.solve 2 (λ α β → (α :* conₜ T₀) :+ (β :* conₜ T₀) := conₜ T₀) refl a b

-- ★ I 落在 Z·span{I, r} 里 ⇒ Z 不是零矩阵
plI→nonzero : ∀ Z r → InPl Z (mm₃ Z r) I₃ → ¬ (∀ p q → Z p q ≡ T₀)
plI→nonzero Z r ((a , b) , e) h = T₁≢T₀ step
  where
  zz : ∀ p q → mm₃ Z r p q ≡ T₀
  zz p q = trans (mm₃-cong Z (λ u v → T₀) r r p q (λ u v → h u v) (λ u v → refl)) (zero-act r p q)

  step : I₃ fzero fzero ≡ T₀
  step =
    trans (sym (e fzero fzero))
         (trans (lin₂-gen-eq a b Z (mm₃ Z r) (λ u v → T₀) (λ u v → T₀)
                    (λ u v → h u v) zz fzero fzero)
               (lin₂-zero a b fzero fzero))

-- 参数的三分量按 Fin 3 读
coef₃ : Trip3 → Fin 3 → Trit
coef₃ (x , y , z) fzero = x
coef₃ (x , y , z) (fsuc fzero) = y
coef₃ (x , y , z) (fsuc (fsuc fzero)) = z

-- ★ 一份里 V 是 Z 的左逆（Z·V = I）⇒ 也是右逆（V·Z = I）：一份里的乘法交换
inv-left→right : ∀ k s s′ →
                 (∀ p q → mm₃ (span-par (repOf k) (repOf² k) s) (span-par (repOf k) (repOf² k) s′) p q ≡ I₃ p q) →
                 ∀ p q → mm₃ (span-par (repOf k) (repOf² k) s′) (span-par (repOf k) (repOf² k) s) p q ≡ I₃ p q
inv-left→right k (x , y , z) (x′ , y′ , z′) ei p q =
  trans (sym (reps-mul-comm k (coef₃ (x , y , z)) (coef₃ (x′ , y′ , z′)) p q)) (ei p q)

-- ★ Z、Z·r 都在 span{I, r′} 里，Z 在 span{r′, r′²} 里有左逆 V ⇒ r 在 span{r′, r′²} 里
--   r = V·(Z·r) = (V·Z)·r = r，是 span{r′, r′²} 里两个成员的乘积
orbit-rep-ne-out : ∀ k k′ Z Zr a b a′ b′ x y z →
                   (∀ p q → span-par (repOf k′) (repOf² k′) (a , b , T₀) p q ≡ Z p q) →
                   (∀ p q → span-par (repOf k′) (repOf² k′) (a′ , b′ , T₀) p q ≡ Zr p q) →
                   (∀ p q → mm₃ Z (repOf k) p q ≡ Zr p q) →
                   (∀ p q → mm₃ (span-par (repOf k′) (repOf² k′) (a , b , T₀))
                                (span-par (repOf k′) (repOf² k′) (x , y , z)) p q ≡ I₃ p q) →
                   k ≢ k′ → ⊥
orbit-rep-ne-out k k′ Z Zr a b a′ b′ x y z eZ eZr eZZr ei ne = sep
  where
  V = span-par (repOf k′) (repOf² k′) (x , y , z)

  ZV : ∀ p q → mm₃ Z V p q ≡ I₃ p q
  ZV p q =
    trans (mm₃-cong Z (span-par (repOf k′) (repOf² k′) (a , b , T₀)) V V p q (λ u v → sym (eZ u v)) (λ u v → refl))
          (ei p q)

  VZ : ∀ p q → mm₃ V Z p q ≡ I₃ p q
  VZ p q =
    trans (sym (mm₃-cong V V (span-par (repOf k′) (repOf² k′) (a , b , T₀)) Z p q (λ u v → refl) (λ u v → eZ u v)))
          (inv-left→right k′ (a , b , T₀) (x , y , z) ei p q)

  r-eq : ∀ p q → mm₃ V Zr p q ≡ repOf k p q
  r-eq p q =
    trans (sym (mm₃-cong V V (mm₃ Z (repOf k)) Zr p q (λ u v → refl) (λ u v → eZZr u v)))
          (trans (sym (mm₃-assoc V Z (repOf k) p q))
                 (trans (mm₃-cong (mm₃ V Z) I₃ (repOf k) (repOf k) p q (λ u v → VZ u v) (λ u v → refl))
                        (mm₃-identityˡ (repOf k) p q)))

  r∈ : InSpan (repOf k′) (repOf² k′) (mm₃ V (span-par (repOf k′) (repOf² k′) (a′ , b′ , T₀)))
  r∈ = reps-mul-closed k′ (x , y , z) (a′ , b′ , T₀)

  sep : ⊥
  sep = proj₂ (copies-sep k′ k (λ e → ne (sym e)))
         (InSpan-elem-cong (repOf k′) (repOf² k′) (mm₃ V (span-par (repOf k′) (repOf² k′) (a′ , b′ , T₀))) (repOf k)
            (λ p q → trans (mm₃-cong V V (span-par (repOf k′) (repOf² k′) (a′ , b′ , T₀)) Zr p q (λ u v → refl) eZr)
                          (r-eq p q))
            r∈)

-- ★ Y·span{I, repOf k} 与 Y′·span{I, repOf k′} 是同一个平面而 k ≠ k′ ⇒ 矛盾
--   做法：Z = Y′⁻¹·Y 给出 Z·span{I, r} = span{I, r′}。Z 与 Z·r 都在 span{I, r′} 里，Z ≠ 0
--   （I 落在 Z·span{I, r} 里），于是 Z 在 span{r′, r′²} 里有逆，r 随之落在 span{r′, r′²} 里；
--   而表里不同的两份不同（copies-sep）
orbit-rep-ne : ∀ Y Y′ k k′ → det₃ Y′ ≢ T₀ →
              SamePlane (mm₃ Y I₃) (mm₃ Y (repOf k)) (mm₃ Y′ I₃) (mm₃ Y′ (repOf k′)) →
              k ≢ k′ → ⊥
orbit-rep-ne Y Y′ k k′ ne′ hyp ne = out (reps-mul-inv k′ (a , b , T₀) (all-trip-∈ a b T₀))
  where
  Z = mm₃ (minv Y′) Y
  Zr = mm₃ Z (repOf k)

  same = pull-same Y Y′ (repOf k) (repOf k′) ne′ hyp

  z-in : InPl I₃ (repOf k′) Z
  z-in = proj₁ same Z (InPl-U Z Zr)

  zr-in : InPl I₃ (repOf k′) Zr
  zr-in = proj₁ same Zr (InPl-V Z Zr)

  i-in : InPl Z Zr I₃
  i-in = proj₂ same I₃ (InPl-U I₃ (repOf k′))

  a = proj₁ (proj₁ z-in)
  b = proj₂ (proj₁ z-in)
  a′ = proj₁ (proj₁ zr-in)
  b′ = proj₂ (proj₁ zr-in)

  eZ : ∀ p q → span-par (repOf k′) (repOf² k′) (a , b , T₀) p q ≡ Z p q
  eZ p q = trans (span-par-lin₂ (repOf k′) (repOf² k′) a b p q) (proj₂ z-in p q)

  eZr : ∀ p q → span-par (repOf k′) (repOf² k′) (a′ , b′ , T₀) p q ≡ Zr p q
  eZr p q = trans (span-par-lin₂ (repOf k′) (repOf² k′) a′ b′ p q) (proj₂ zr-in p q)

  out : (∀ p q → span-par (repOf k′) (repOf² k′) (a , b , T₀) p q ≡ T₀) ⊎
        Σ Trip3 (λ s′ → InSpan (repOf k′) (repOf² k′) (span-par (repOf k′) (repOf² k′) s′) ×
                        (∀ p q → mm₃ (span-par (repOf k′) (repOf² k′) (a , b , T₀))
                                     (span-par (repOf k′) (repOf² k′) s′) p q ≡ I₃ p q)) →
        ⊥
  out (inj₁ z) = plI→nonzero Z (repOf k) i-in (λ p q → trans (sym (eZ p q)) (z p q))
  out (inj₂ ((x , y , z) , _ , ei)) =
    orbit-rep-ne-out k k′ Z Zr a b a′ b′ x y z eZ eZr (λ p q → refl) ei ne

-- ★★ 不同代表元给出的平面不在同一个轨道里：Y·span{I, repOf k} = Y′·span{I, repOf k′} ⇒ k = k′
--   （只要 Y′ 可逆）
orbit-rep-inj : ∀ Y Y′ k k′ → det₃ Y′ ≢ T₀ →
               SamePlane (mm₃ Y I₃) (mm₃ Y (repOf k)) (mm₃ Y′ I₃) (mm₃ Y′ (repOf k′)) →
               k ≡ k′
orbit-rep-inj Y Y′ k k′ ne′ hyp with k ≟ k′
... | yes e = e
... | no ne = ⊥-elim (orbit-rep-ne Y Y′ k k′ ne′ hyp ne)

-- ★★ 合起来：(k, Y) ↦ Y·span{I, repOf k} 在「Y、Y′ 归一化，Y′ 可逆」上是单射
orbit-inj : ∀ Y Y′ k k′ → det₃ Y′ ≢ T₀ → nrm? Y ≡ true → nrm? Y′ ≡ true →
           SamePlane (mm₃ Y I₃) (mm₃ Y (repOf k)) (mm₃ Y′ I₃) (mm₃ Y′ (repOf k′)) →
           k ≡ k′ × (∀ p q → Y p q ≡ Y′ p q)
orbit-inj Y Y′ k k′ ne′ hY hY′ hyp = e , inj
  where
  e = orbit-rep-inj Y Y′ k k′ ne′ hyp

  hyp′ = subst (λ j → SamePlane (mm₃ Y I₃) (mm₃ Y (repOf k)) (mm₃ Y′ I₃) (mm₃ Y′ (repOf j))) (sym e) hyp

  inj = nrm-orbit-inj (repOf k) (repOf² k) (reps-distinctᵖ k)
           (mat≡ᵇ-true (mm₃ (repOf k) (repOf k)) (repOf² k) (reps-sqᵖ k)) Y Y′ ne′ hY hY′ hyp′

------------------------------------------------------------------------
-- §7 同一份里过 I 的平面：显式的 Z（代数核心）
------------------------------------------------------------------------

-- 第一变元的线性性
mm₃-lin₂ˡ : ∀ a b U V W p q → mm₃ (lin₂ a b U V) W p q ≡ lin₂ a b (mm₃ U W) (mm₃ V W) p q
mm₃-lin₂ˡ a b U V W p q =
  trans (mm₃-addˡ (λ u v → a ⊗ (U u v)) (λ u v → b ⊗ (V u v)) W p q)
        (cong₂ _⊕_ (mm₃-scaleˡ a U W p q) (mm₃-scaleˡ b V W p q))

-- N = y·R + z·R² 左乘 R：逐位是 y·R² + z·R³，而 R³ = c₀·I + c₁·R + c₂·R²
--   （照 mm₃ 的定义展开：先拆加法、再提系数；R·R = R² 与 R²·R = c₀·I + c₁·R + c₂·R² 是前提）
NR-eq : ∀ R R2 c₀ c₁ c₂ y z →
        (∀ p q → mm₃ R R p q ≡ R2 p q) →
        (∀ p q → mm₃ R2 R p q ≡ span-par R R2 (c₀ , c₁ , c₂) p q) →
        ∀ p q → mm₃ (λ φ ψ → (y ⊗ (R φ ψ)) ⊕ (z ⊗ (R2 φ ψ))) R p q ≡
                (y ⊗ (R2 p q)) ⊕ (z ⊗ ((c₀ ⊗ (I₃ p q)) ⊕ ((c₁ ⊗ (R p q)) ⊕ (c₂ ⊗ (R2 p q)))))
NR-eq R R2 c₀ c₁ c₂ y z sq cube p q =
  trans (mm₃-addˡ (λ φ ψ → y ⊗ (R φ ψ)) (λ φ ψ → z ⊗ (R2 φ ψ)) R p q)
        (cong₂ _⊕_ (trans (mm₃-scaleˡ y R R p q) (cong (λ w → y ⊗ w) (sq p q)))
                   (trans (mm₃-scaleˡ z R2 R p q)
                          (cong (λ w → z ⊗ w) (trans (cube p q) refl))))

-- Z 的 I 分量、Z·R 关于 (I , N) 的两个参数
--   x′ = y² + y·z·c₂ − z²·c₁；a = z²·c₀；b = y + z·c₂
x′-of : Trit → Trit → Trit → Trit → Trit
x′-of y z c₁ c₂ = ((y ⊗ y) ⊕ ((y ⊗ z) ⊗ c₂)) ⊕ (negate ((z ⊗ z) ⊗ c₁))

a-of : Trit → Trit → Trit
a-of z c₀ = (z ⊗ z) ⊗ c₀

b-of : Trit → Trit → Trit → Trit
b-of y z c₂ = y ⊕ (z ⊗ c₂)

-- ★ Z = x′·I + z·N 左乘 R：Z·R = a·I + b·N（逐位等式）
--   即 Z·R 落在过 I 的平面 span{I, N} 里。核对：x′ + z²·c₁ = y·b，z·y + z²·c₂ = z·b
--   （写之前把逐位恒等式照定义展开，在 GF(3) 上全枚举 243 组）
ZR-eq : ∀ R R2 c₀ c₁ c₂ y z →
        (∀ p q → mm₃ R R p q ≡ R2 p q) →
        (∀ p q → mm₃ R2 R p q ≡ span-par R R2 (c₀ , c₁ , c₂) p q) →
        ∀ p q → mm₃ (lin₂ (x′-of y z c₁ c₂) z I₃ (λ φ ψ → (y ⊗ (R φ ψ)) ⊕ (z ⊗ (R2 φ ψ)))) R p q ≡
                lin₂ (a-of z c₀) (b-of y z c₂) I₃ (λ φ ψ → (y ⊗ (R φ ψ)) ⊕ (z ⊗ (R2 φ ψ))) p q
ZR-eq R R2 c₀ c₁ c₂ y z sq cube p q =
  trans (mm₃-lin₂ˡ (x′-of y z c₁ c₂) z I₃ (λ φ ψ → (y ⊗ (R φ ψ)) ⊕ (z ⊗ (R2 φ ψ))) R p q)
        (trans (cong₂ _⊕_ (cong (λ w → (x′-of y z c₁ c₂) ⊗ w) (mm₃-identityˡ R p q))
                          (cong (λ w → z ⊗ w) (NR-eq R R2 c₀ c₁ c₂ y z sq cube p q)))
               (TritSolver.solve 8
                  (λ α β γ δ ε ζ η θ →
                    ((((α :* α) :+ ((α :* β) :* ε)) :+ (:- ((β :* β) :* δ))) :* ζ)
                    :+
                    (β :* ((α :* η) :+ (β :* ((γ :* θ) :+ ((δ :* ζ) :+ (ε :* η))))))
                    :=
                    (((β :* β) :* γ) :* θ)
                    :+
                    ((α :+ (β :* ε)) :* ((α :* ζ) :+ (β :* η))))
                  refl y z c₀ c₁ c₂ (R p q) (R2 p q) (I₃ p q)))

-- span-par R R² (T₀ , y , z) 与 y·R + z·R² 逐位相同
span-par-yz : ∀ R R2 y z p q → span-par R R2 (T₀ , y , z) p q ≡ (y ⊗ (R p q)) ⊕ (z ⊗ (R2 p q))
span-par-yz R R2 y z p q =
  TritSolver.solve 5 (λ α β γ δ ω → (conₜ T₀ :* ω) :+ ((α :* γ) :+ (β :* δ)) := (α :* γ) :+ (β :* δ))
    refl y z (R p q) (R2 p q) (I₃ p q)

-- 三元组的三个分量重新拼起来还是它
trip-η : ∀ (s : Trip3) → (proj₁ s , proj₁ (proj₂ s) , proj₂ (proj₂ s)) ≡ s
trip-η (x , y , z) = refl

-- 表里的结构常数：R²·R 的参数的三个分量
cube-c₀ : Fin 144 → Trit
cube-c₀ k = proj₁ (tb k (fsuc (fsuc fzero)) (fsuc fzero))

cube-c₁ : Fin 144 → Trit
cube-c₁ k = proj₁ (proj₂ (tb k (fsuc (fsuc fzero)) (fsuc fzero)))

cube-c₂ : Fin 144 → Trit
cube-c₂ k = proj₂ (proj₂ (tb k (fsuc (fsuc fzero)) (fsuc fzero)))

-- ★ 表里的一份：N = span-par R R² (T₀ , y , z)，Z = x′·I + z·N，则 Z·R = a·I + b·N
--   R³ 的参数 (c₀ , c₁ , c₂) 取自库里的结构常数 tb k 2 1（tb-eq）
copy-ZR : ∀ k y z p q →
          mm₃ (lin₂ (x′-of y z (cube-c₁ k) (cube-c₂ k)) z I₃ (span-par (repOf k) (repOf² k) (T₀ , y , z)))
            (repOf k) p q ≡
          lin₂ (a-of z (cube-c₀ k)) (b-of y z (cube-c₂ k)) I₃ (span-par (repOf k) (repOf² k) (T₀ , y , z)) p q
copy-ZR k y z p q =
  trans (mm₃-cong (lin₂ x′ z I₃ N) (lin₂ x′ z I₃ N₀) R R p q
           (λ u v → cong (λ w → (x′ ⊗ (I₃ u v)) ⊕ (z ⊗ w)) (span-par-yz R R2 y z u v))
           (λ u v → refl))
        (trans (ZR-eq R R2 c₀ c₁ c₂ y z (mat≡ᵇ-true (mm₃ R R) R2 (reps-sqᵖ k)) cube p q)
               (cong (λ w → (a ⊗ (I₃ p q)) ⊕ (b ⊗ w)) (sym (span-par-yz R R2 y z p q))))
  where
  R = repOf k
  R2 = repOf² k
  c₀ = cube-c₀ k
  c₁ = cube-c₁ k
  c₂ = cube-c₂ k
  x′ = x′-of y z c₁ c₂
  a = a-of z c₀
  b = b-of y z c₂
  N = span-par R R2 (T₀ , y , z)
  N₀ = λ φ ψ → (y ⊗ (R φ ψ)) ⊕ (z ⊗ (R2 φ ψ))

  -- R²·R 的参数：结构常数三元组拆成三个分量再交给 ZR-eq
  cube : ∀ φ ψ → mm₃ R2 R φ ψ ≡ span-par R R2 (c₀ , c₁ , c₂) φ ψ
  cube φ ψ =
    trans (sym (tb-eq k (fsuc (fsuc fzero)) (fsuc fzero) φ ψ))
          (cong (λ s → span-par R R2 s φ ψ) (sym (trip-η (tb k (fsuc (fsuc fzero)) (fsuc fzero)))))
