{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- ②-3：F₂₇ 的 144 个嵌入——代表元表与它的内核判定。承 ②-0（F27Span）→ ②-1（F27Gen）→ ②-2（F27SpanEq）。
--
-- 数学背景：N ∈ M₃(F₃) 没有 F₃ 特征值（共 3456 个，OrbitCount27 的 noEigCount-3456）时，
--   S(N) = span{I₃, N, N²}，写成参数形式 span-par N N² (x , y , z) = x·I₃ + y·N + z·N²（F27Copies）。
--   27 个参数给出 27 个不同的矩阵（F27SpanEq 的 span-inj）；代表元 rep N 是 24 个非纯量成员里按位最小的那个
--   （F27Copies 的 span-rep-param）；S(N) = S(rep N)（F27SpanEq 的 S⊆rep / rep⊆S）。
--   本件把全部代表元列成一张表 reps：144 对，第 k 项的两个分量是 repOf k 与它的平方 repOf² k。
--   表由 Python 全枚举生成（engineering/kernel_checks/probe-27-bridge/gen_reps.py --emit；两套独立的编码互相
--   对账），不手打。内核只做判定。
--
-- 本件证明的（都是内核定理；没有列出的说法不在本件里）：
--   ★ reps-complete：每个无特征值的 N，rep N 是表里的某一个（对 3⁹ 个矩阵全枚举；查表走两级下标表）。
--   ★★ copies-classify：每个 S(N) 都是表里的某一份——存在 k，对任意 M：M ∈ S(N) ⟺ M ∈ S(repOf k)。
--   ★★ copies-sep：下标不同的两份不同——repOf k ∈ S(repOf k) 且 repOf k ∉ S(repOf k′)。
--     [由这两条与 reps-144 推出：互不相同的 S(N) 恰有 144 个。这一句没有打包成一条计数定理。]
--   ★★ S-mul-closed / S-mul-comm / S-mul-inv：每份 S(N) 对乘法封闭、乘法交换、非零元有逆（逆仍在这一份里）。
--   ★★ S-24：每份的成员按参数分——① 非纯量参数（ns-trip，24 个）给出的成员都无特征值；② 不同参数给出不同成员；
--     ③ 纯量成员（3 个）都有特征值；④ 无特征值的成员都由非纯量参数给出。
--     表里的每一份另有直接按成员数的判定 reps-count24（无特征值的成员恰 24 个）。
--
-- 怎么证的（路线是量出来的，见 docs/decisions/勘误-27状态机.md 第十二批）：
--   · 表上的布尔事实全部由内核算：单独编成事实模块时 35 秒（含写接口）。封闭 / 交换只枚举每份 9 个基元素的乘积
--     （basis-closed / basis-comm），求逆只枚举每份 27 个成员（reps-inv），分离是 144 × 144 格（reps-sepᵇ），
--     完备性对 3456 个无特征值的 N 查两级下标表（reps-complete）。
--     按成员暴力枚举 27 × 27 个乘积的做法太慢：交换 61 秒、封闭约 168 秒；用 genR 逐项查表的完备性 580 秒内没跑完。
--   · 一般 N 经 copies-classify 归到表里的某一份；成员的乘积按 mm₃ 的双线性展开成 9 个基元素乘积的线性组合
--     （F27MulLin 的 mm₃-lin；本件的 reps-mul-sum / reps-mul-eq），所以「基元素乘积在份里」⟹「份对乘法封闭」。
--   · 读法上的一个坑：布尔事实是「对表里每一项 rq 成立」，式子里写的是 (proj₁ rq , proj₂ rq)；定理要的是
--     (repOf k , repOf² k)。两者只差一个定义展开，但不能让内核自己做这个转换——两个 span-distinct? 的应用相比，
--     第一个参数只要差写法（另一个参数逐字相同也一样），45 秒内跑不完；只有第二个参数差写法才是秒级。这是实测
--     （最小复现：engineering/kernel_checks/probe-27-bridge/kernel-eval/ConvSlowSlow.agda），范围只有 span-distinct?，
--     为什么第一个参数特殊没有确认 [未验证·机制推测]。所以读法一律先把事实读在 (repOf k , repOf² k) 上
--     （式子代入后由内核直接归约），要换写法的地方走显式的等式 reps-entry-pair 与 subst（at-repOf）。
--
-- 成本读数（2026-12-16，依赖的接口文件已在 _build/ 里）：整份编译 57–62 秒（含写接口；六次实测 61、62、59、59、58、57 秒）。分成「表与布尔判定」「命题层」两个模块单独量时分别是 35 秒、34 秒（各含几秒的依赖加载）。命题层全是符号推演，不含枚举。
--
-- 复用（先查后写）：span-par / span-rep-param / all-trit / all-trip / ns-trip / scalar? / mat≡ᵇ / no-eigᵐ / span-distinct? /
--   in-span? / is-rep / decAllTrit⁹（F27Copies）；F27-basis / F27-coef / InSpan / InSpan-par / par-InSpan / in-span?→InSpan /
--   in-span?→InSpan-at / InSpan→in-span? / span-par-read / par-coef / mat≡ᵇ-true / T→≡true / ≡true→T / lookup-all /
--   lookup-all² / any-witness / any-filterᵇ⁻ / ∈-filterᵇ⁺ / all-trip-∈ / all-trit-∈（F27Span）；genN / genN² / genR / genR² /
--   nonscalar-no-eig / scalar-eig-all（F27Gen）；In-S / InSpan→In-S / In-S→InSpan / S⊆rep / rep⊆S / span-inj /
--   _⊕ₜ_ / _⊗ₜ_ / span-par-scale′ / span-par-add′ / span-par-one（F27SpanEq）；mm₃-cong / mm₃-lin（F27MulLin）；
--   par（Matrix3SubspaceGF3）；mm₃（TensorRankTransportGF3）；sumFin-cong（GF3LaplacianN）；sumFin-split（GF3BlockSplit）；
--   sumFin-swap₃（TensorRankFlattenGF3）；TritSolver（RingTheory/TritStdlibRing）；⊗-identityʳ / ⊗-comm（Base/Trit）；
--   bool-false-true（TransTable27）；decBoolEq / isYes-holds（Relation27）；noEig / mk（OrbitCount27）；
--   combine / #_（Data.Fin）、Vec 的 lookup、∈-allFin、any⁻、Data.Bool.ListAction 的 all / any（stdlib）。
--   库里没有、本件新写的：任意余域的 9 元合同 cong₉′（Matrix3DetGF3 的 cong₉ 余域是 Trit）；
--   「不等 ⇒ 判定为 no」的 ≢→≟（stdlib 的 Relation.Nullary / PropEq.Properties 里没找到）；
--   第二、第三个基元素的读法 span-par-N / span-par-N2（库里只有第一个基元素的 span-par-one）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.F27Reps where
open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; not; if_then_else_; T)
open import Data.List using (List; []; _∷_; map; allFin; length; filterᵇ; lookup)
open import Data.Bool.ListAction using (all; any)
open import Data.Fin using (Fin; combine; #_) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec using (Vec) renaming ([] to v[]; _∷_ to _v∷_; lookup to vlookup)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ⌊_⌋)
open import Relation.Nullary.Decidable.Core using (_→?_)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToFin3)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.OrbitCount27 using (mk; noEig)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.F27Copies
  using (Trip3; all-trit; all-trip; ns-trip; scalar?; mat≡ᵇ; no-eigᵐ; span-par; span-distinct?; in-span?;
         is-rep; span-rep-param; decAllTrit⁹)
open import Data.List.Relation.Unary.Any as Any using (Any; here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-allFin)
open import Data.List.Relation.Unary.Any.Properties using (any⁻)
open import Sovereign.Logic.F27Span
  using (F27-basis; F27-coef; InSpan; InSpan-par; par-InSpan; in-span?→InSpan; in-span?→InSpan-at; InSpan→in-span?;
         span-par-read; par-coef; mat≡ᵇ-true; T→≡true; ≡true→T; lookup-all; lookup-all²; any-witness;
         any-filterᵇ⁻; ∈-filterᵇ⁺; all-trip-∈; all-trit-∈)
open import Sovereign.Logic.F27Gen using (genN; genN²; genR; genR²; nonscalar-no-eig; scalar-eig-all)
open import Sovereign.Logic.F27SpanEq
  using (In-S; InSpan→In-S; In-S→InSpan; S⊆rep; rep⊆S; span-inj; _⊕ₜ_; _⊗ₜ_; span-par-scale′; span-par-add′)
open import Sovereign.Logic.F27MulLin using (mm₃-cong; mm₃-lin)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation using (¬_)
open import Sovereign.Base.Trit using (_⊕_; _⊗_; ⊗-identityʳ; ⊗-comm)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3BlockSplit using (sumFin-split)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (sumFin-swap₃)
open import Sovereign.Logic.TransTable27 using (bool-false-true)

open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver
  using (_:=_; _:+_; _:*_)
  renaming (con to conₜ)

--------------------------------------------------------------------------------
-- 1. 表：144 对 (R , R²)，第 k 项的两个分量记作 repOf k、repOf² k
--------------------------------------------------------------------------------

-- 表：144 对 (R , R²)
reps : List (Mat₃ × Mat₃)
reps =
  ((mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀) , (mk T₁ T₁ T₀ T₁ T₂ T₁ T₀ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₁) , (mk T₁ T₁ T₁ T₁ T₂ T₂ T₁ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₂ T₀) , (mk T₁ T₂ T₀ T₁ T₀ T₁ T₀ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₂ T₂) , (mk T₁ T₂ T₂ T₁ T₀ T₀ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₁ T₂ T₁ T₁) , (mk T₂ T₁ T₁ T₂ T₂ T₂ T₂ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₁ T₂ T₁ T₂) , (mk T₂ T₁ T₂ T₂ T₂ T₀ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₁ T₂ T₂ T₀) , (mk T₂ T₂ T₀ T₂ T₀ T₁ T₀ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₁ T₂ T₂ T₁) , (mk T₂ T₂ T₁ T₂ T₀ T₂ T₂ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₂ T₁ T₁ T₀) , (mk T₁ T₁ T₀ T₂ T₀ T₂ T₀ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₂ T₁ T₁ T₂) , (mk T₁ T₁ T₂ T₂ T₀ T₀ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₂ T₁ T₂ T₀) , (mk T₁ T₂ T₀ T₂ T₂ T₂ T₀ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₂ T₁ T₂ T₁) , (mk T₁ T₂ T₁ T₂ T₂ T₁ T₁ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₂ T₂ T₁ T₀) , (mk T₂ T₁ T₀ T₁ T₀ T₂ T₀ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₂ T₂ T₁ T₁) , (mk T₂ T₁ T₁ T₁ T₀ T₁ T₂ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₂ T₂ T₂ T₁) , (mk T₂ T₂ T₁ T₁ T₂ T₁ T₂ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₂ T₂ T₂ T₂) , (mk T₂ T₂ T₂ T₁ T₂ T₀ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₁ T₁ T₁ T₀) , (mk T₁ T₁ T₀ T₁ T₂ T₂ T₀ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₁ T₁ T₁ T₂) , (mk T₁ T₁ T₂ T₁ T₂ T₁ T₂ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₁ T₁ T₂ T₀) , (mk T₁ T₂ T₀ T₁ T₀ T₂ T₀ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₁ T₁ T₂ T₁) , (mk T₁ T₂ T₁ T₁ T₀ T₀ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₁ T₂ T₁ T₁) , (mk T₂ T₁ T₁ T₂ T₂ T₀ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₁ T₂ T₁ T₂) , (mk T₂ T₁ T₂ T₂ T₂ T₁ T₁ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₁ T₂ T₂ T₀) , (mk T₂ T₂ T₀ T₂ T₀ T₂ T₀ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₁ T₂ T₂ T₂) , (mk T₂ T₂ T₂ T₂ T₀ T₁ T₁ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₂ T₁ T₁ T₀) , (mk T₁ T₁ T₀ T₂ T₀ T₁ T₀ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₂ T₁ T₁ T₁) , (mk T₁ T₁ T₁ T₂ T₀ T₀ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₂ T₁ T₂ T₀) , (mk T₁ T₂ T₀ T₂ T₂ T₁ T₀ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₂ T₁ T₂ T₂) , (mk T₁ T₂ T₂ T₂ T₂ T₂ T₂ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₂ T₂ T₁ T₀) , (mk T₂ T₁ T₀ T₁ T₀ T₁ T₀ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₂ T₂ T₁ T₂) , (mk T₂ T₁ T₂ T₁ T₀ T₂ T₁ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₂ T₂ T₂ T₁) , (mk T₂ T₂ T₁ T₁ T₂ T₀ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₀ T₂ T₂ T₂ T₂ T₂) , (mk T₂ T₂ T₂ T₁ T₂ T₂ T₁ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₀ T₀ T₁ T₂) , (mk T₀ T₁ T₂ T₀ T₀ T₁ T₁ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₀ T₀ T₂ T₁) , (mk T₀ T₂ T₁ T₀ T₀ T₁ T₂ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₀ T₁ T₁ T₀) , (mk T₁ T₁ T₀ T₀ T₀ T₁ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₀ T₁ T₁ T₁) , (mk T₁ T₁ T₁ T₀ T₀ T₁ T₂ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₀ T₁ T₂ T₀) , (mk T₁ T₂ T₀ T₀ T₀ T₁ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₀ T₁ T₂ T₂) , (mk T₁ T₂ T₂ T₀ T₀ T₁ T₁ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₀ T₂ T₁ T₂) , (mk T₂ T₁ T₂ T₀ T₀ T₁ T₂ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₀ T₂ T₂ T₁) , (mk T₂ T₂ T₁ T₀ T₀ T₁ T₁ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₁ T₀ T₁ T₀) , (mk T₀ T₁ T₀ T₀ T₁ T₁ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₁ T₀ T₁ T₁) , (mk T₀ T₁ T₁ T₀ T₁ T₂ T₁ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₁ T₀ T₂ T₁) , (mk T₀ T₂ T₁ T₀ T₂ T₂ T₂ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₁ T₁ T₁ T₂) , (mk T₁ T₁ T₂ T₁ T₁ T₀ T₀ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₁ T₁ T₂ T₁) , (mk T₁ T₂ T₁ T₁ T₂ T₂ T₀ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₁ T₂ T₁ T₂) , (mk T₂ T₁ T₂ T₂ T₁ T₀ T₂ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₁ T₂ T₂ T₀) , (mk T₂ T₂ T₀ T₂ T₂ T₁ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₁ T₂ T₂ T₂) , (mk T₂ T₂ T₂ T₂ T₂ T₀ T₀ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₂ T₀ T₁ T₂) , (mk T₀ T₁ T₂ T₀ T₂ T₂ T₁ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₂ T₀ T₂ T₀) , (mk T₀ T₂ T₀ T₀ T₁ T₁ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₂ T₀ T₂ T₂) , (mk T₀ T₂ T₂ T₀ T₁ T₂ T₂ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₂ T₁ T₁ T₂) , (mk T₁ T₁ T₂ T₂ T₂ T₂ T₀ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₂ T₁ T₂ T₁) , (mk T₁ T₂ T₁ T₂ T₁ T₀ T₀ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₂ T₂ T₁ T₀) , (mk T₂ T₁ T₀ T₁ T₂ T₁ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₂ T₂ T₁ T₁) , (mk T₂ T₁ T₁ T₁ T₂ T₀ T₀ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₀ T₂ T₂ T₂ T₁) , (mk T₂ T₂ T₁ T₁ T₁ T₀ T₁ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₀ T₀ T₁ T₁) , (mk T₀ T₁ T₁ T₁ T₁ T₁ T₁ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₀ T₀ T₁ T₂) , (mk T₀ T₁ T₂ T₁ T₁ T₁ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₀ T₀ T₂ T₀) , (mk T₀ T₂ T₀ T₁ T₁ T₁ T₂ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₀ T₀ T₂ T₂) , (mk T₀ T₂ T₂ T₁ T₁ T₁ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₀ T₁ T₂ T₀) , (mk T₁ T₂ T₀ T₁ T₁ T₁ T₂ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₀ T₁ T₂ T₁) , (mk T₁ T₂ T₁ T₁ T₁ T₁ T₀ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₀ T₂ T₁ T₀) , (mk T₂ T₁ T₀ T₁ T₁ T₁ T₁ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₀ T₂ T₁ T₁) , (mk T₂ T₁ T₁ T₁ T₁ T₁ T₀ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₁ T₀ T₁ T₀) , (mk T₀ T₁ T₀ T₁ T₂ T₂ T₁ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₁ T₀ T₁ T₁) , (mk T₀ T₁ T₁ T₁ T₂ T₀ T₁ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₁ T₀ T₂ T₀) , (mk T₀ T₂ T₀ T₁ T₀ T₂ T₂ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₁ T₀ T₂ T₁) , (mk T₀ T₂ T₁ T₁ T₀ T₀ T₂ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₁ T₁ T₂ T₁) , (mk T₁ T₂ T₁ T₂ T₀ T₀ T₀ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₁ T₁ T₂ T₂) , (mk T₁ T₂ T₂ T₂ T₀ T₁ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₁ T₂ T₁ T₀) , (mk T₂ T₁ T₀ T₀ T₂ T₂ T₁ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₁ T₁ T₂ T₁ T₂) , (mk T₂ T₁ T₂ T₀ T₂ T₁ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₀ T₀ T₁ T₀) , (mk T₀ T₁ T₀ T₂ T₁ T₁ T₁ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₀ T₀ T₁ T₁) , (mk T₀ T₁ T₁ T₂ T₁ T₁ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₀ T₀ T₂ T₁) , (mk T₀ T₂ T₁ T₂ T₁ T₁ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₀ T₀ T₂ T₂) , (mk T₀ T₂ T₂ T₂ T₁ T₁ T₂ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₀ T₁ T₁ T₀) , (mk T₁ T₁ T₀ T₂ T₁ T₁ T₁ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₀ T₁ T₁ T₂) , (mk T₁ T₁ T₂ T₂ T₁ T₁ T₀ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₀ T₂ T₂ T₀) , (mk T₂ T₂ T₀ T₂ T₁ T₁ T₂ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₀ T₂ T₂ T₂) , (mk T₂ T₂ T₂ T₂ T₁ T₁ T₀ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₂ T₀ T₁ T₀) , (mk T₀ T₁ T₀ T₂ T₀ T₂ T₁ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₂ T₀ T₁ T₂) , (mk T₀ T₁ T₂ T₂ T₀ T₀ T₁ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₂ T₀ T₂ T₀) , (mk T₀ T₂ T₀ T₂ T₂ T₂ T₂ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₂ T₀ T₂ T₂) , (mk T₀ T₂ T₂ T₂ T₂ T₀ T₂ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₂ T₁ T₁ T₁) , (mk T₁ T₁ T₁ T₁ T₀ T₁ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₂ T₁ T₁ T₂) , (mk T₁ T₁ T₂ T₁ T₀ T₀ T₀ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₂ T₂ T₂ T₀) , (mk T₂ T₂ T₀ T₀ T₂ T₂ T₂ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₁ T₂ T₂ T₂ T₂ T₁) , (mk T₂ T₂ T₁ T₀ T₂ T₁ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₀ T₀ T₁ T₁) , (mk T₀ T₁ T₁ T₀ T₀ T₂ T₂ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₀ T₀ T₂ T₂) , (mk T₀ T₂ T₂ T₀ T₀ T₂ T₁ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₀ T₁ T₁ T₀) , (mk T₁ T₁ T₀ T₀ T₀ T₂ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₀ T₁ T₁ T₂) , (mk T₁ T₁ T₂ T₀ T₀ T₂ T₁ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₀ T₁ T₂ T₀) , (mk T₁ T₂ T₀ T₀ T₀ T₂ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₀ T₁ T₂ T₁) , (mk T₁ T₂ T₁ T₀ T₀ T₂ T₂ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₀ T₂ T₁ T₁) , (mk T₂ T₁ T₁ T₀ T₀ T₂ T₁ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₀ T₂ T₂ T₂) , (mk T₂ T₂ T₂ T₀ T₀ T₂ T₂ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₁ T₀ T₁ T₀) , (mk T₀ T₁ T₀ T₀ T₁ T₂ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₁ T₀ T₁ T₂) , (mk T₀ T₁ T₂ T₀ T₁ T₁ T₂ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₁ T₀ T₂ T₂) , (mk T₀ T₂ T₂ T₀ T₂ T₁ T₁ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₁ T₁ T₁ T₁) , (mk T₁ T₁ T₁ T₁ T₁ T₀ T₀ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₁ T₁ T₂ T₂) , (mk T₁ T₂ T₂ T₁ T₂ T₁ T₀ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₁ T₂ T₁ T₁) , (mk T₂ T₁ T₁ T₂ T₁ T₀ T₁ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₁ T₂ T₂ T₀) , (mk T₂ T₂ T₀ T₂ T₂ T₂ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₁ T₂ T₂ T₁) , (mk T₂ T₂ T₁ T₂ T₂ T₀ T₀ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₂ T₀ T₁ T₁) , (mk T₀ T₁ T₁ T₀ T₂ T₁ T₂ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₂ T₀ T₂ T₀) , (mk T₀ T₂ T₀ T₀ T₁ T₂ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₂ T₀ T₂ T₁) , (mk T₀ T₂ T₁ T₀ T₁ T₁ T₁ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₂ T₁ T₁ T₁) , (mk T₁ T₁ T₁ T₂ T₂ T₁ T₀ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₂ T₁ T₂ T₂) , (mk T₁ T₂ T₂ T₂ T₁ T₀ T₀ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₂ T₂ T₁ T₀) , (mk T₂ T₁ T₀ T₁ T₂ T₂ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₂ T₂ T₁ T₂) , (mk T₂ T₁ T₂ T₁ T₂ T₀ T₀ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₀ T₂ T₂ T₂ T₂) , (mk T₂ T₂ T₂ T₁ T₁ T₀ T₂ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₀ T₀ T₁ T₀) , (mk T₀ T₁ T₀ T₂ T₁ T₂ T₂ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₀ T₀ T₁ T₂) , (mk T₀ T₁ T₂ T₂ T₁ T₂ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₀ T₀ T₂ T₁) , (mk T₀ T₂ T₁ T₂ T₁ T₂ T₁ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₀ T₀ T₂ T₂) , (mk T₀ T₂ T₂ T₂ T₁ T₂ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₀ T₁ T₁ T₀) , (mk T₁ T₁ T₀ T₂ T₁ T₂ T₂ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₀ T₁ T₁ T₁) , (mk T₁ T₁ T₁ T₂ T₁ T₂ T₀ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₀ T₂ T₂ T₀) , (mk T₂ T₂ T₀ T₂ T₁ T₂ T₁ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₀ T₂ T₂ T₁) , (mk T₂ T₂ T₁ T₂ T₁ T₂ T₀ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₂ T₀ T₁ T₀) , (mk T₀ T₁ T₀ T₂ T₀ T₁ T₂ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₂ T₀ T₁ T₁) , (mk T₀ T₁ T₁ T₂ T₀ T₀ T₂ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₂ T₀ T₂ T₀) , (mk T₀ T₂ T₀ T₂ T₂ T₁ T₁ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₂ T₀ T₂ T₁) , (mk T₀ T₂ T₁ T₂ T₂ T₀ T₁ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₂ T₁ T₁ T₁) , (mk T₁ T₁ T₁ T₁ T₀ T₀ T₀ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₂ T₁ T₁ T₂) , (mk T₁ T₁ T₂ T₁ T₀ T₂ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₂ T₂ T₂ T₀) , (mk T₂ T₂ T₀ T₀ T₂ T₁ T₁ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₁ T₂ T₂ T₂ T₂) , (mk T₂ T₂ T₂ T₀ T₂ T₂ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₀ T₀ T₁ T₁) , (mk T₀ T₁ T₁ T₁ T₁ T₂ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₀ T₀ T₁ T₂) , (mk T₀ T₁ T₂ T₁ T₁ T₂ T₂ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₀ T₀ T₂ T₀) , (mk T₀ T₂ T₀ T₁ T₁ T₂ T₁ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₀ T₀ T₂ T₁) , (mk T₀ T₂ T₁ T₁ T₁ T₂ T₁ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₀ T₁ T₂ T₀) , (mk T₁ T₂ T₀ T₁ T₁ T₂ T₁ T₁ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₀ T₁ T₂ T₂) , (mk T₁ T₂ T₂ T₁ T₁ T₂ T₀ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₀ T₂ T₁ T₀) , (mk T₂ T₁ T₀ T₁ T₁ T₂ T₂ T₂ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₀ T₂ T₁ T₂) , (mk T₂ T₁ T₂ T₁ T₁ T₂ T₀ T₁ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₁ T₀ T₁ T₀) , (mk T₀ T₁ T₀ T₁ T₂ T₁ T₂ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₁ T₀ T₁ T₂) , (mk T₀ T₁ T₂ T₁ T₂ T₀ T₂ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₁ T₀ T₂ T₀) , (mk T₀ T₂ T₀ T₁ T₀ T₁ T₁ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₁ T₀ T₂ T₂) , (mk T₀ T₂ T₂ T₁ T₀ T₀ T₁ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₁ T₁ T₂ T₁) , (mk T₁ T₂ T₁ T₂ T₀ T₂ T₂ T₀ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₁ T₁ T₂ T₂) , (mk T₁ T₂ T₂ T₂ T₀ T₀ T₀ T₂ T₁)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₁ T₂ T₁ T₀) , (mk T₂ T₁ T₀ T₀ T₂ T₁ T₂ T₂ T₀)) ∷
  ((mk T₀ T₀ T₁ T₂ T₂ T₁ T₂ T₁ T₁) , (mk T₂ T₁ T₁ T₀ T₂ T₂ T₁ T₀ T₁)) ∷
  []

reps-144 : length reps ≡ 144
reps-144 = refl

reps-entry : Fin 144 → Mat₃ × Mat₃
reps-entry k = lookup reps (subst (λ n → Fin n) (sym reps-144) k)


repOf : Fin 144 → Mat₃
repOf k = proj₁ (reps-entry k)

repOf² : Fin 144 → Mat₃
repOf² k = proj₂ (reps-entry k)

--------------------------------------------------------------------------------
-- 2. 表上的布尔判定（全部由内核算）
--------------------------------------------------------------------------------

-- 每一对的第二项是第一项的平方
reps-sq : all (λ rq → mat≡ᵇ (mm₃ (proj₁ rq) (proj₁ rq)) (proj₂ rq)) reps ≡ true
reps-sq = refl

-- 每个代表元无特征值
reps-no-eig : all (λ rq → no-eigᵐ (proj₁ rq)) reps ≡ true
reps-no-eig = refl

-- 每个代表元自身就是它那一份的代表元
reps-is-rep : all (λ rq → is-rep (proj₁ rq) (proj₂ rq)) reps ≡ true
reps-is-rep = refl

-- 每一份的 27 个成员两两不同
reps-distinct : all (λ rq → span-distinct? (proj₁ rq) (proj₂ rq)) reps ≡ true
reps-distinct = refl

-- 每一份的 24 个非纯量元无特征值；3 个纯量元有特征值
reps-nonscalar-no-eig : all (λ rq → all (λ s → no-eigᵐ (span-par (proj₁ rq) (proj₂ rq) s)) ns-trip) reps ≡ true
reps-nonscalar-no-eig = refl

reps-scalar-eig : all (λ rq → all (λ x → not (no-eigᵐ (span-par (proj₁ rq) (proj₂ rq) (x , T₀ , T₀)))) all-trit)
                        reps ≡ true
reps-scalar-eig = refl

-- 每一份里无特征值的成员恰 24 个（按参数数）
reps-count24 : all (λ rq → (length (filterᵇ (λ s → no-eigᵐ (span-par (proj₁ rq) (proj₂ rq) s)) all-trip)) ≡ᵇ 24)
                        reps ≡ true
reps-count24 = refl

-- 求逆的判据：成员是零元就算通过；否则在 27 个参数里找乘积为 I₃ 的
mem-inv? : Mat₃ → Mat₃ → Trip3 → Bool
mem-inv? R R2 s =
  if mat≡ᵇ (span-par R R2 s) (span-par R R2 (T₀ , T₀ , T₀)) then true
  else any (λ s′ → mat≡ᵇ (mm₃ (span-par R R2 s) (span-par R R2 s′)) I₃) all-trip

-- 每一份里非零元有逆
reps-inv : all (λ rq → all (λ s → mem-inv? (proj₁ rq) (proj₂ rq) s) all-trip) reps ≡ true
reps-inv = refl

-- 分离矩阵的一项：参数按模式绑定，查表只走一遍
sepTest : Mat₃ × Mat₃ → Mat₃ × Mat₃ → Bool
sepTest (r , r2) (r′ , _) = not (in-span? r r2 r′)

-- 分离矩阵的一格：下标相同就跳过，否则后一份的代表元不属于前一份
sepCell : Fin 144 → Fin 144 → Bool
sepCell k k′ = if ⌊ k ≟ k′ ⌋ then true else sepTest (reps-entry k) (reps-entry k′)

-- 两两分离
reps-sepᵇ : all (λ k → all (λ k′ → sepCell k k′) (allFin 144)) (allFin 144) ≡ true
reps-sepᵇ = refl

-- 每份只查 9 个基元素的乘积：仍在那一份里；并且乘法交换
basis-closed : all (λ rq → all (λ u → all (λ v → in-span? (proj₁ rq) (proj₂ rq)
                                                     (mm₃ (F27-basis (proj₁ rq) (proj₂ rq) u)
                                                          (F27-basis (proj₁ rq) (proj₂ rq) v)))
                                      (allFin 3)) (allFin 3)) reps ≡ true
basis-closed = refl

basis-comm : all (λ rq → all (λ u → all (λ v → mat≡ᵇ (mm₃ (F27-basis (proj₁ rq) (proj₂ rq) u)
                                                          (F27-basis (proj₁ rq) (proj₂ rq) v))
                                                 (mm₃ (F27-basis (proj₁ rq) (proj₂ rq) v)
                                                      (F27-basis (proj₁ rq) (proj₂ rq) u)))
                                     (allFin 3)) (allFin 3)) reps ≡ true
basis-comm = refl

-- 键：代表元矩阵去掉 (0,0)、(0,1) 后的 7 个分量，左边的分量是高位（stdlib 的 combine）；分两层，移位少
key₃ : Trit → Trit → Trit → Fin 27
key₃ e₂ e₃ e₄ = combine (tritToFin3 e₂) (combine (tritToFin3 e₃) (tritToFin3 e₄))

key₄ : Trit → Trit → Trit → Trit → Fin 81
key₄ e₅ e₆ e₇ e₈ =
  combine (tritToFin3 e₅) (combine (tritToFin3 e₆) (combine (tritToFin3 e₇) (tritToFin3 e₈)))

idxTable : Vec (Vec (Fin 144) 81) 27
idxTable =   (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 1 v∷ # 0 v∷
    # 2 v∷ # 0 v∷ # 3 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 4 v∷ # 5 v∷
    # 6 v∷ # 7 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 8 v∷ # 0 v∷ # 9 v∷
    # 10 v∷ # 11 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 12 v∷ # 13 v∷ # 0 v∷
    # 0 v∷ # 14 v∷ # 15 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 16 v∷ # 0 v∷ # 17 v∷
    # 18 v∷ # 19 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 20 v∷ # 21 v∷
    # 22 v∷ # 0 v∷ # 23 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 24 v∷ # 25 v∷ # 0 v∷
    # 26 v∷ # 0 v∷ # 27 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 28 v∷ # 0 v∷ # 29 v∷
    # 0 v∷ # 30 v∷ # 31 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 32 v∷
    # 0 v∷ # 33 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 34 v∷ # 35 v∷ # 0 v∷
    # 36 v∷ # 0 v∷ # 37 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 38 v∷
    # 0 v∷ # 39 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 40 v∷ # 41 v∷ # 0 v∷
    # 0 v∷ # 42 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 43 v∷
    # 0 v∷ # 44 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 45 v∷
    # 46 v∷ # 0 v∷ # 47 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 48 v∷
    # 49 v∷ # 0 v∷ # 50 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 51 v∷
    # 0 v∷ # 52 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 53 v∷ # 54 v∷ # 0 v∷
    # 0 v∷ # 55 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 56 v∷ # 57 v∷
    # 58 v∷ # 0 v∷ # 59 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 60 v∷ # 61 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 62 v∷ # 63 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 64 v∷ # 65 v∷ # 0 v∷
    # 66 v∷ # 67 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 68 v∷ # 69 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 70 v∷ # 0 v∷ # 71 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 72 v∷ # 73 v∷ # 0 v∷
    # 0 v∷ # 74 v∷ # 75 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 76 v∷ # 0 v∷ # 77 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 78 v∷ # 0 v∷ # 79 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 80 v∷ # 0 v∷ # 81 v∷
    # 82 v∷ # 0 v∷ # 83 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 84 v∷ # 85 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 86 v∷ # 87 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 88 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 89 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 90 v∷ # 0 v∷ # 91 v∷
    # 92 v∷ # 93 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 94 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 95 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 96 v∷ # 0 v∷ # 97 v∷
    # 0 v∷ # 0 v∷ # 98 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 99 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 100 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 101 v∷ # 0 v∷
    # 102 v∷ # 103 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 104 v∷ # 0 v∷
    # 105 v∷ # 106 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 107 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 108 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 109 v∷ # 0 v∷ # 110 v∷
    # 0 v∷ # 0 v∷ # 111 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 112 v∷ # 0 v∷ # 113 v∷
    # 0 v∷ # 114 v∷ # 115 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 116 v∷ # 117 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 118 v∷ # 119 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 120 v∷ # 121 v∷ # 0 v∷
    # 122 v∷ # 123 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 124 v∷ # 125 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 126 v∷ # 0 v∷ # 127 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 128 v∷ # 129 v∷
    # 130 v∷ # 131 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 132 v∷ # 0 v∷ # 133 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 134 v∷ # 0 v∷ # 135 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 136 v∷ # 0 v∷ # 137 v∷
    # 138 v∷ # 0 v∷ # 139 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 140 v∷ # 141 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 142 v∷ # 143 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  (# 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷
    # 0 v∷ # 0 v∷ # 0 v∷ v[]) v∷
  v[]

-- N 的代表元（由参数 s 给出）在表里的下标
rep-index : Mat₃ → Mat₃ → Trip3 → Fin 144
rep-index N N2 (x , y , z) =
  vlookup (vlookup idxTable (key₃ (span-par N N2 (x , y , z) fzero (fsuc (fsuc fzero)))
                                      (span-par N N2 (x , y , z) (fsuc fzero) fzero)
                                      (span-par N N2 (x , y , z) (fsuc fzero) (fsuc fzero))))
          (key₄ (span-par N N2 (x , y , z) (fsuc fzero) (fsuc (fsuc fzero)))
                (span-par N N2 (x , y , z) (fsuc (fsuc fzero)) fzero)
                (span-par N N2 (x , y , z) (fsuc (fsuc fzero)) (fsuc fzero))
                (span-par N N2 (x , y , z) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))))

-- 查到的表项先用模式绑定一次（否则 9 个分量的比较里查表要重算 9 遍），再与 N 的代表元逐位比较
foundEq : Mat₃ × Mat₃ → Mat₃ → Bool
foundEq (r , _) M = mat≡ᵇ r M

repFound-at : Mat₃ → Mat₃ → Trip3 → Bool
repFound-at N N2 s = foundEq (reps-entry (rep-index N N2 s)) (span-par N N2 s)

repFound : Mat₃ → Mat₃ → Bool
repFound N N2 = repFound-at N N2 (span-rep-param N N2)

-- 表里的每一个代表元都查到自己的下标
reps-idx : all (λ k → if ⌊ rep-index (repOf k) (reps-entry k .proj₂) (span-rep-param (repOf k) (reps-entry k .proj₂)) ≟ k ⌋ then true else false)
                (allFin 144) ≡ true
reps-idx = refl

-- 完备：每个无特征值的 N，它的代表元是表里的某一个
reps-complete : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
                repFound (genN a b c d e f g h i) (genN² a b c d e f g h i) ≡ true
reps-complete =
  isYes-holds
    (decAllTrit⁹
      (λ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
         repFound (genN a b c d e f g h i) (genN² a b c d e f g h i) ≡ true)
      (λ a b c d e f g h i →
         decBoolEq (noEig a b c d e f g h i) true →?
         decBoolEq (repFound (genN a b c d e f g h i) (genN² a b c d e f g h i)) true))
    refl

--------------------------------------------------------------------------------
-- 3. 读成命题
--------------------------------------------------------------------------------

lookup∈ : {A : Set} → (xs : List A) → (k : Fin (length xs)) → lookup xs k ∈ xs
lookup∈ (x ∷ xs) fzero = here refl
lookup∈ (x ∷ xs) (fsuc k) = there (lookup∈ xs k)

trip∈all-trip : ∀ s → s ∈ all-trip
trip∈all-trip (x , y , z) = all-trip-∈ x y z

reps-entry∈ : ∀ k → reps-entry k ∈ reps
reps-entry∈ k = lookup∈ reps (subst (λ n → Fin n) (sym reps-144) k)

-- 表项的两个分量合起来就是表项本身（直和的 η）。
-- 写成等式是为了把「对表项成立」换成「对 (repOf k , repOf² k) 成立」时走显式的 subst，不让内核在两种写法之间
-- 自己做转换：实测 span-distinct? 的两个参数都只在写法上不同时，内核的转换 30 秒内跑不完；
-- 只差一个参数、或者换成 mat≡ᵇ 都只要 3 秒（2026-12-16，探针 T18 / T19 / T22）。
reps-entry-pair : ∀ k → reps-entry k ≡ (repOf k , repOf² k)
reps-entry-pair k = refl

repOf∈ : ∀ k → (repOf k , repOf² k) ∈ reps
repOf∈ k = subst (λ rq → rq ∈ reps) (reps-entry-pair k) (reps-entry∈ k)

on-pair : (Mat₃ → Mat₃ → Set) → Mat₃ × Mat₃ → Set
on-pair Q rq = Q (proj₁ rq) (proj₂ rq)

at-pair : (Q : Mat₃ → Mat₃ → Set) → ∀ rq → Q (proj₁ rq) (proj₂ rq) → on-pair Q rq
at-pair Q rq h = h

-- 「对第 k 项的两个分量说的」可以从「对表项说的」显式换过来
at-repOf : (Q : Mat₃ → Mat₃ → Set) → ∀ k → Q (proj₁ (reps-entry k)) (proj₂ (reps-entry k)) → Q (repOf k) (repOf² k)
at-repOf Q k h = subst (on-pair Q) (reps-entry-pair k) (at-pair Q (reps-entry k) h)

-- 表上的一层 / 两层 / 三层布尔事实：对表里的每一项成立
reps-allᵖ : (f : Mat₃ × Mat₃ → Bool) → all f reps ≡ true → ∀ rq → rq ∈ reps → f rq ≡ true
reps-allᵖ f h rq rq∈ = T→≡true (lookup-all f reps h rq rq∈)

reps-all²ᵖ : {A : Set} → (f : Mat₃ × Mat₃ → A → Bool) (l : List A) →
             all (λ rq → all (λ s → f rq s) l) reps ≡ true →
             ∀ rq → rq ∈ reps → ∀ s → s ∈ l → f rq s ≡ true
reps-all²ᵖ f l h rq rq∈ s s∈ =
  T→≡true (lookup-all (λ s′ → f rq s′) l (T→≡true (lookup-all (λ rq′ → all (λ s′ → f rq′ s′) l) reps h rq rq∈)) s s∈)

lookup-all³ : ∀ {A B C : Set} (f : A → B → C → Bool) l l′ l″ →
              all (λ x → all (λ y → all (λ z → f x y z) l″) l′) l ≡ true →
              ∀ x y z → x ∈ l → y ∈ l′ → z ∈ l″ → T (f x y z)
lookup-all³ f l l′ l″ h x y z x∈ y∈ z∈ =
  lookup-all (λ z′ → f x y z′) l″ inner z z∈
  where
  two : all (λ y′ → all (λ z′ → f x y′ z′) l″) l′ ≡ true
  two = T→≡true (lookup-all (λ x′ → all (λ y′ → all (λ z′ → f x′ y′ z′) l″) l′) l h x x∈)
  inner : all (λ z′ → f x y z′) l″ ≡ true
  inner = T→≡true (lookup-all (λ y′ → all (λ z′ → f x y′ z′) l″) l′ two y y∈)

reps-all³ᵖ : {B C : Set} → (f : Mat₃ × Mat₃ → B → C → Bool) (l′ : List B) (l″ : List C) →
             all (λ rq → all (λ s → all (λ s′ → f rq s s′) l″) l′) reps ≡ true →
             ∀ rq → rq ∈ reps → ∀ s s′ → s ∈ l′ → s′ ∈ l″ → f rq s s′ ≡ true
reps-all³ᵖ f l′ l″ h rq rq∈ s s′ s∈ s′∈ =
  T→≡true (lookup-all³ f reps l′ l″ h rq s s′ rq∈ s∈ s′∈)

-- 逐条读出：都读在第 k 项的两个分量上（式子里的 (proj₁ rq , proj₂ rq) 代入 (repOf k , repOf² k) 后
-- 由内核直接归约，不需要在两种写法之间做转换）
reps-sqᵖ : ∀ k → mat≡ᵇ (mm₃ (repOf k) (repOf k)) (repOf² k) ≡ true
reps-sqᵖ k =
  reps-allᵖ (λ rq → mat≡ᵇ (mm₃ (proj₁ rq) (proj₁ rq)) (proj₂ rq)) reps-sq (repOf k , repOf² k) (repOf∈ k)

reps-no-eigᵖ : ∀ k → no-eigᵐ (repOf k) ≡ true
reps-no-eigᵖ k = reps-allᵖ (λ rq → no-eigᵐ (proj₁ rq)) reps-no-eig (repOf k , repOf² k) (repOf∈ k)

reps-distinctᵖ : ∀ k → span-distinct? (repOf k) (repOf² k) ≡ true
reps-distinctᵖ k =
  reps-allᵖ (λ rq → span-distinct? (proj₁ rq) (proj₂ rq)) reps-distinct (repOf k , repOf² k) (repOf∈ k)

reps-nonscalar-no-eigᵖ : ∀ k s → s ∈ ns-trip → no-eigᵐ (span-par (repOf k) (repOf² k) s) ≡ true
reps-nonscalar-no-eigᵖ k s s∈ =
  reps-all²ᵖ (λ rq s → no-eigᵐ (span-par (proj₁ rq) (proj₂ rq) s)) ns-trip reps-nonscalar-no-eig
    (repOf k , repOf² k) (repOf∈ k) s s∈

reps-scalar-eigᵖ : ∀ k x → not (no-eigᵐ (span-par (repOf k) (repOf² k) (x , T₀ , T₀))) ≡ true
reps-scalar-eigᵖ k x =
  reps-all²ᵖ (λ rq x → not (no-eigᵐ (span-par (proj₁ rq) (proj₂ rq) (x , T₀ , T₀)))) all-trit reps-scalar-eig
    (repOf k , repOf² k) (repOf∈ k) x (all-trit-∈ x)

reps-count24ᵖ : ∀ k → ((length (filterᵇ (λ s → no-eigᵐ (span-par (repOf k) (repOf² k) s)) all-trip)) ≡ᵇ 24) ≡ true
reps-count24ᵖ k =
  reps-allᵖ (λ rq → (length (filterᵇ (λ s → no-eigᵐ (span-par (proj₁ rq) (proj₂ rq) s)) all-trip)) ≡ᵇ 24)
    reps-count24 (repOf k , repOf² k) (repOf∈ k)

reps-invᵖ : ∀ k s → s ∈ all-trip → mem-inv? (repOf k) (repOf² k) s ≡ true
reps-invᵖ k s s∈ =
  reps-all²ᵖ (λ rq s → mem-inv? (proj₁ rq) (proj₂ rq) s) all-trip reps-inv (repOf k , repOf² k) (repOf∈ k) s s∈

-- 基元素的乘积仍在那一份里；基元素的乘积交换
reps-basis-closedᵖ : ∀ k u v →
                     in-span? (repOf k) (repOf² k)
                              (mm₃ (F27-basis (repOf k) (repOf² k) u) (F27-basis (repOf k) (repOf² k) v)) ≡ true
reps-basis-closedᵖ k u v =
  reps-all³ᵖ (λ rq u v → in-span? (proj₁ rq) (proj₂ rq)
                              (mm₃ (F27-basis (proj₁ rq) (proj₂ rq) u) (F27-basis (proj₁ rq) (proj₂ rq) v)))
             (allFin 3) (allFin 3) basis-closed (repOf k , repOf² k) (repOf∈ k) u v (∈-allFin u) (∈-allFin v)

reps-basis-commᵖ : ∀ k u v →
                   mat≡ᵇ (mm₃ (F27-basis (repOf k) (repOf² k) u) (F27-basis (repOf k) (repOf² k) v))
                        (mm₃ (F27-basis (repOf k) (repOf² k) v) (F27-basis (repOf k) (repOf² k) u)) ≡ true
reps-basis-commᵖ k u v =
  reps-all³ᵖ (λ rq u v → mat≡ᵇ (mm₃ (F27-basis (proj₁ rq) (proj₂ rq) u) (F27-basis (proj₁ rq) (proj₂ rq) v))
                                      (mm₃ (F27-basis (proj₁ rq) (proj₂ rq) v) (F27-basis (proj₁ rq) (proj₂ rq) u)))
             (allFin 3) (allFin 3) basis-comm (repOf k , repOf² k) (repOf∈ k) u v (∈-allFin u) (∈-allFin v)

-- 两个读法（参数按模式绑定只是为了让查表只走一遍）
sepTest-read : ∀ rq rq′ → sepTest rq rq′ ≡ not (in-span? (proj₁ rq) (proj₂ rq) (proj₁ rq′))
sepTest-read (r , r2) (r′ , r2′) = refl

foundEq-read : ∀ rq M → foundEq rq M ≡ mat≡ᵇ (proj₁ rq) M
foundEq-read (r , _) M = refl

-- 「不等」的判定就是 no（判定值写成显式参数，所以不需要在开变量上归约 ≟）
≢→≟ : ∀ {A : Set} (_≟_ : (x y : A) → Dec (x ≡ y)) {x y : A} → x ≢ y →
      Σ (x ≢ y) (λ nq → (x ≟ y) ≡ no nq)
≢→≟ _≟_ {x = x} {y = y} ne = aux (x ≟ y)
  where
  aux : (d : Dec (x ≡ y)) → Σ (x ≢ y) (λ nq → d ≡ no nq)
  aux (yes eq) = ⊥-elim (ne eq)
  aux (no nq) = nq , refl

-- 下标不同时，分离矩阵的那一格就是 sepTest
sepCell-no : ∀ k k′ → k ≢ k′ → sepCell k k′ ≡ sepTest (reps-entry k) (reps-entry k′)
sepCell-no k k′ ne =
  cong (λ d → if ⌊ d ⌋ then true else sepTest (reps-entry k) (reps-entry k′)) (proj₂ (≢→≟ _≟_ ne))

not≡true→≡false : ∀ b → not b ≡ true → b ≡ false
not≡true→≡false true h = ⊥-elim (bool-false-true h)
not≡true→≡false false h = refl

-- in-span? 为 false ⟹ 不是成员
not-in-span : ∀ N N2 M → not (in-span? N N2 M) ≡ true → ¬ InSpan N N2 M
not-in-span N N2 M h m =
  bool-false-true (trans (sym (not≡true→≡false (in-span? N N2 M) h)) (InSpan→in-span? N N2 M m))

-- ★★ 两两分离（命题）：下标不同的两份，后一份的代表元不属于前一份
reps-sepᵖ : ∀ k k′ → k ≢ k′ → not (in-span? (repOf k) (repOf² k) (repOf k′)) ≡ true
reps-sepᵖ k k′ ne = step₃
  where
  step₁ : not (in-span? (proj₁ (reps-entry k)) (proj₂ (reps-entry k)) (proj₁ (reps-entry k′))) ≡ true
  step₁ =
    T→≡true (subst T (trans (sepCell-no k k′ ne) (sepTest-read (reps-entry k) (reps-entry k′)))
               (lookup-all² sepCell (allFin 144) (allFin 144) reps-sepᵇ k k′ (∈-allFin k) (∈-allFin k′)))
  step₂ : not (in-span? (proj₁ (reps-entry k)) (proj₂ (reps-entry k)) (repOf k′)) ≡ true
  step₂ = at-repOf (λ R′ R2′ → not (in-span? (proj₁ (reps-entry k)) (proj₂ (reps-entry k)) R′) ≡ true) k′ step₁
  step₃ : not (in-span? (repOf k) (repOf² k) (repOf k′)) ≡ true
  step₃ = at-repOf (λ R R2 → not (in-span? R R2 (repOf k′)) ≡ true) k step₂

-- 完备（命题）：由参数给出的代表元是表里的某一个
repFound-at-read : ∀ N N2 s → repFound-at N N2 s ≡ true →
                   Σ (Fin 144) (λ k → mat≡ᵇ (repOf k) (span-par N N2 s) ≡ true)
repFound-at-read N N2 s h =
  rep-index N N2 s ,
  subst (λ rq → mat≡ᵇ (proj₁ rq) (span-par N N2 s) ≡ true) (reps-entry-pair (rep-index N N2 s))
    (trans (foundEq-read (reps-entry (rep-index N N2 s)) (span-par N N2 s)) h)

-- ★ 完备：对全部无特征值的 N
reps-completeᵖ : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
                 Σ (Fin 144) (λ k → mat≡ᵇ (repOf k) (genR a b c d e f g h i) ≡ true)
reps-completeᵖ a b c d e f g h i nxe =
  repFound-at-read (genN a b c d e f g h i) (genN² a b c d e f g h i)
    (span-rep-param (genN a b c d e f g h i) (genN² a b c d e f g h i))
    (reps-complete a b c d e f g h i nxe)

--------------------------------------------------------------------------------
-- 4. 恰 144 份
--------------------------------------------------------------------------------

-- 张成只看基的逐位取值；成员也只看逐位取值
par-cong : ∀ {u} (B B′ : Fin u → Mat₃) (c : Fin u → Trit) p q →
           (∀ k → B k p q ≡ B′ k p q) → par B c p q ≡ par B′ c p q
par-cong B B′ c p q h = sumFin-cong (λ k → cong (λ t → (c k) ⊗ t) (h k))

InSpan-cong : ∀ N N2 N′ N2′ M → (∀ p q → N p q ≡ N′ p q) → (∀ p q → N2 p q ≡ N2′ p q) →
              InSpan N N2 M → InSpan N′ N2′ M
InSpan-cong N N2 N′ N2′ M e1 e2 m = par-InSpan N′ N2′ M (proj₁ w) eq
  where
  w = InSpan-par N N2 M m
  basis : ∀ k p q → F27-basis N N2 k p q ≡ F27-basis N′ N2′ k p q
  basis fzero p q = refl
  basis (fsuc fzero) p q = e1 p q
  basis (fsuc (fsuc fzero)) p q = e2 p q
  eq : ∀ p q → M p q ≡ par (F27-basis N′ N2′) (proj₁ w) p q
  eq p q =
    trans (proj₂ w p q) (par-cong (F27-basis N N2) (F27-basis N′ N2′) (proj₁ w) p q (λ k → basis k p q))

InSpan-elem-cong : ∀ N N2 M M′ → (∀ p q → M p q ≡ M′ p q) → InSpan N N2 M → InSpan N N2 M′
InSpan-elem-cong N N2 M M′ e m =
  par-InSpan N N2 M′ (proj₁ w) (λ p q → trans (sym (e p q)) (proj₂ w p q))
  where
  w = InSpan-par N N2 M m

-- 第二、第三个基元素给出 N、N²（整系数环恒等式，各 3 个变量；第一个基元素给出 I₃ 是库里的 span-par-one）。
-- 不能用 refl：Trit 的 _⊗_ 第二个子句 _ ⊗ T₀ 要先看第二个参数的构造形式，
-- T₁ ⊗ (repOf k p q) 在 k 是变量时归约不了。
span-par-N : ∀ N N2 p q → span-par N N2 (T₀ , T₁ , T₀) p q ≡ N p q
span-par-N N N2 p q =
  TritSolver.solve 3 (λ α β γ → (conₜ T₀ :* α) :+ ((conₜ T₁ :* β) :+ (conₜ T₀ :* γ)) := β)
    refl (I₃ p q) (N p q) (N2 p q)

span-par-N2 : ∀ N N2 p q → span-par N N2 (T₀ , T₀ , T₁) p q ≡ N2 p q
span-par-N2 N N2 p q =
  TritSolver.solve 3 (λ α β γ → (conₜ T₀ :* α) :+ ((conₜ T₀ :* β) :+ (conₜ T₁ :* γ)) := γ)
    refl (I₃ p q) (N p q) (N2 p q)

-- 每个参数给出的成员都在张成里；每个代表元属于自己那一份
span-par-self : ∀ R R2 s → InSpan R R2 (span-par R R2 s)
span-par-self R R2 (x , y , z) = in-span?→InSpan-at R R2 (span-par R R2 (x , y , z)) x y z (λ p q → refl)

repOf-self : ∀ k → InSpan (repOf k) (repOf² k) (repOf k)
repOf-self k = in-span?→InSpan-at (repOf k) (repOf² k) (repOf k) T₀ T₁ T₀ (span-par-N (repOf k) (repOf² k))

-- ★★ 每个 S(N) 都是表里的某一份
copies-classify : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
                  Σ (Fin 144) λ k → ∀ M →
                    (InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
                     InSpan (repOf k) (repOf² k) M) ×
                    (InSpan (repOf k) (repOf² k) M →
                     InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M)
copies-classify a b c d e f g h i nxe = k , (λ M → to M , from M)
  where
  w = reps-completeᵖ a b c d e f g h i nxe
  k = proj₁ w
  eR : ∀ p q → repOf k p q ≡ genR a b c d e f g h i p q
  eR = mat≡ᵇ-true _ _ (proj₂ w)
  sq : ∀ p q → mm₃ (repOf k) (repOf k) p q ≡ repOf² k p q
  sq = mat≡ᵇ-true _ _ (reps-sqᵖ k)
  eR2 : ∀ p q → repOf² k p q ≡ genR² a b c d e f g h i p q
  eR2 p q =
    trans (sym (sq p q))
          (mm₃-cong (repOf k) (genR a b c d e f g h i) (repOf k) (genR a b c d e f g h i) p q eR eR)
  to : ∀ M → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
       InSpan (repOf k) (repOf² k) M
  to M m =
    InSpan-cong (genR a b c d e f g h i) (genR² a b c d e f g h i) (repOf k) (repOf² k) M
      (λ p q → sym (eR p q)) (λ p q → sym (eR2 p q)) (S⊆rep a b c d e f g h i nxe M m)
  from : ∀ M → InSpan (repOf k) (repOf² k) M →
         InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M
  from M m =
    rep⊆S a b c d e f g h i nxe M
      (InSpan-cong (repOf k) (repOf² k) (genR a b c d e f g h i) (genR² a b c d e f g h i) M eR eR2 m)

-- ★★ 表里不同的两份是不同的份：repOf k 属于第 k 份；下标不同的 repOf k′ 不属于第 k 份
--     （所以第 k 份 ≠ 第 k′ 份：两份相同的话 repOf k′ 就落在第 k 份里了）
copies-sep : ∀ k k′ → k ≢ k′ → InSpan (repOf k) (repOf² k) (repOf k) × ¬ InSpan (repOf k) (repOf² k) (repOf k′)
copies-sep k k′ ne = repOf-self k , not-in-span (repOf k) (repOf² k) (repOf k′) (reps-sepᵖ k k′ ne)

--------------------------------------------------------------------------------
-- 5. 每一份对乘法封闭、乘法交换、非零元有逆
--------------------------------------------------------------------------------

-- 参数三元组上的有限和（逐坐标）
ΣT : ∀ n → (Fin n → Trip3) → Trip3
ΣT zero u = T₀ , T₀ , T₀
ΣT (suc n) u = (u fzero) ⊕ₜ (ΣT n (λ k → u (fsuc k)))

-- 参数的线性组合：成员的带系数和仍是成员
span-comb : ∀ R R2 n (u : Fin n → Trip3) (c : Fin n → Trit) p q →
            sumFin {n} (λ k → (c k) ⊗ span-par R R2 (u k) p q) ≡
            span-par R R2 (ΣT n (λ k → (c k) ⊗ₜ u k)) p q
span-comb R R2 zero u c p q = refl
span-comb R R2 (suc n) u c p q = trans step1 (trans step2 (trans step3 (sym step4)))
  where
  hd = (c fzero) ⊗ span-par R R2 (u fzero) p q
  tl = ΣT n (λ k → (c (fsuc k)) ⊗ₜ u (fsuc k))
  step1 : sumFin {suc n} (λ k → (c k) ⊗ span-par R R2 (u k) p q) ≡
          hd ⊕ sumFin {n} (λ k → (c (fsuc k)) ⊗ span-par R R2 (u (fsuc k)) p q)
  step1 = sumFin-split (λ k → (c k) ⊗ span-par R R2 (u k) p q)
  step2 : hd ⊕ sumFin {n} (λ k → (c (fsuc k)) ⊗ span-par R R2 (u (fsuc k)) p q) ≡
          hd ⊕ span-par R R2 tl p q
  step2 = cong (λ y → hd ⊕ y) (span-comb R R2 n (λ k → u (fsuc k)) (λ k → c (fsuc k)) p q)
  step3 : hd ⊕ span-par R R2 tl p q ≡
          span-par R R2 ((c fzero) ⊗ₜ (u fzero)) p q ⊕ span-par R R2 tl p q
  step3 = cong (λ x → x ⊕ span-par R R2 tl p q) (sym (span-par-scale′ R R2 (c fzero) (u fzero) p q))
  step4 : span-par R R2 (((c fzero) ⊗ₜ (u fzero)) ⊕ₜ tl) p q ≡
          span-par R R2 ((c fzero) ⊗ₜ (u fzero)) p q ⊕ span-par R R2 tl p q
  step4 = span-par-add′ R R2 ((c fzero) ⊗ₜ (u fzero)) tl p q

-- 参数的不带系数和：成员的和仍是成员
span-sum : ∀ R R2 n (u : Fin n → Trip3) p q →
           sumFin {n} (λ k → span-par R R2 (u k) p q) ≡ span-par R R2 (ΣT n u) p q
span-sum R R2 zero u p q = refl
span-sum R R2 (suc n) u p q = trans step1 (trans step2 (sym step3))
  where
  tl = ΣT n (λ k → u (fsuc k))
  step1 : sumFin {suc n} (λ k → span-par R R2 (u k) p q) ≡
          span-par R R2 (u fzero) p q ⊕ sumFin {n} (λ k → span-par R R2 (u (fsuc k)) p q)
  step1 = sumFin-split (λ k → span-par R R2 (u k) p q)
  step2 : span-par R R2 (u fzero) p q ⊕ sumFin {n} (λ k → span-par R R2 (u (fsuc k)) p q) ≡
          span-par R R2 (u fzero) p q ⊕ span-par R R2 tl p q
  step2 = cong (λ y → span-par R R2 (u fzero) p q ⊕ y) (span-sum R R2 n (λ k → u (fsuc k)) p q)
  step3 : span-par R R2 ((u fzero) ⊕ₜ tl) p q ≡ span-par R R2 (u fzero) p q ⊕ span-par R R2 tl p q
  step3 = span-par-add′ R R2 (u fzero) tl p q

-- 系数向量给出的成员就是基的线性组合
member-read : ∀ R R2 (c : Fin 3 → Trit) p q →
              span-par R R2 (c fzero , c (fsuc fzero) , c (fsuc (fsuc fzero))) p q ≡
              sumFin (λ a → (c a) ⊗ F27-basis R R2 a p q)
member-read R R2 c p q =
  trans (span-par-read R R2 (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero))) p q) (par-coef R R2 c p q)

-- 基元素乘积的参数（来自内核判定 basis-closed）
basis-prod-in : ∀ k (u v : Fin 3) →
                InSpan (repOf k) (repOf² k) (mm₃ (F27-basis (repOf k) (repOf² k) u) (F27-basis (repOf k) (repOf² k) v))
basis-prod-in k u v =
  in-span?→InSpan (repOf k) (repOf² k) (mm₃ (F27-basis (repOf k) (repOf² k) u) (F27-basis (repOf k) (repOf² k) v))
    (reps-basis-closedᵖ k u v)

tb : Fin 144 → Fin 3 → Fin 3 → Trip3
tb k u v =
  proj₁ (InSpan→In-S (repOf k) (repOf² k) (mm₃ (F27-basis (repOf k) (repOf² k) u) (F27-basis (repOf k) (repOf² k) v))
                      (basis-prod-in k u v))

tb-eq : ∀ k (u v : Fin 3) p q →
        span-par (repOf k) (repOf² k) (tb k u v) p q ≡
        mm₃ (F27-basis (repOf k) (repOf² k) u) (F27-basis (repOf k) (repOf² k) v) p q
tb-eq k u v =
  proj₂ (InSpan→In-S (repOf k) (repOf² k) (mm₃ (F27-basis (repOf k) (repOf² k) u) (F27-basis (repOf k) (repOf² k) v))
                      (basis-prod-in k u v))

-- 两个成员的乘积 = 基元素乘积的双重和（mm₃ 的双线性）。
-- member-read 的方向不能反着用：x ⊕ T₀ 在 x 卡住时归约不了，所以 span-par … ≡ sumFin … 不是定义等价。
reps-mul-sum : ∀ k (c d : Fin 3 → Trit) p q →
               mm₃ (span-par (repOf k) (repOf² k) (c fzero , c (fsuc fzero) , c (fsuc (fsuc fzero))))
                   (span-par (repOf k) (repOf² k) (d fzero , d (fsuc fzero) , d (fsuc (fsuc fzero)))) p q ≡
               sumFin (λ a → sumFin (λ b → ((c a) ⊗ (d b)) ⊗
                                  mm₃ (F27-basis (repOf k) (repOf² k) a) (F27-basis (repOf k) (repOf² k) b) p q))
reps-mul-sum k c d p q =
  trans (mm₃-cong _ _ _ _ p q (λ u v → member-read (repOf k) (repOf² k) c u v)
                        (λ u v → member-read (repOf k) (repOf² k) d u v))
        (mm₃-lin (F27-basis (repOf k) (repOf² k)) (F27-basis (repOf k) (repOf² k)) c d p q)

-- 乘积由一个显式参数给出
reps-mul-eq : ∀ k (c d : Fin 3 → Trit) p q →
              mm₃ (span-par (repOf k) (repOf² k) (c fzero , c (fsuc fzero) , c (fsuc (fsuc fzero))))
                  (span-par (repOf k) (repOf² k) (d fzero , d (fsuc fzero) , d (fsuc (fsuc fzero)))) p q ≡
              span-par (repOf k) (repOf² k) (ΣT 3 (λ a → ΣT 3 (λ b → ((c a) ⊗ (d b)) ⊗ₜ tb k a b))) p q
reps-mul-eq k c d p q = trans s1 (trans s2 (trans s3 s4))
  where
  P : Fin 3 → Fin 3 → Trit
  P a b = mm₃ (F27-basis (repOf k) (repOf² k) a) (F27-basis (repOf k) (repOf² k) b) p q
  s1 : mm₃ (span-par (repOf k) (repOf² k) (c fzero , c (fsuc fzero) , c (fsuc (fsuc fzero))))
          (span-par (repOf k) (repOf² k) (d fzero , d (fsuc fzero) , d (fsuc (fsuc fzero)))) p q ≡
       sumFin (λ a → sumFin (λ b → ((c a) ⊗ (d b)) ⊗ P a b))
  s1 = reps-mul-sum k c d p q
  s2 : sumFin (λ a → sumFin (λ b → ((c a) ⊗ (d b)) ⊗ P a b)) ≡
       sumFin (λ a → sumFin (λ b → ((c a) ⊗ (d b)) ⊗ span-par (repOf k) (repOf² k) (tb k a b) p q))
  s2 = sumFin-cong (λ a → sumFin-cong (λ b → cong (λ t → ((c a) ⊗ (d b)) ⊗ t) (sym (tb-eq k a b p q))))
  s3 : sumFin (λ a → sumFin (λ b → ((c a) ⊗ (d b)) ⊗ span-par (repOf k) (repOf² k) (tb k a b) p q)) ≡
       sumFin (λ a → span-par (repOf k) (repOf² k) (ΣT 3 (λ b → ((c a) ⊗ (d b)) ⊗ₜ tb k a b)) p q)
  s3 = sumFin-cong (λ a → span-comb (repOf k) (repOf² k) 3 (tb k a) (λ b → (c a) ⊗ (d b)) p q)
  s4 : sumFin (λ a → span-par (repOf k) (repOf² k) (ΣT 3 (λ b → ((c a) ⊗ (d b)) ⊗ₜ tb k a b)) p q) ≡
       span-par (repOf k) (repOf² k) (ΣT 3 (λ a → ΣT 3 (λ b → ((c a) ⊗ (d b)) ⊗ₜ tb k a b))) p q
  s4 = span-sum (repOf k) (repOf² k) 3 (λ a → ΣT 3 (λ b → ((c a) ⊗ (d b)) ⊗ₜ tb k a b)) p q

-- ★ 一份（表里的）对乘法封闭：任意两个成员的乘积仍在其中
reps-mul-closed : ∀ k s s′ →
                  InSpan (repOf k) (repOf² k) (mm₃ (span-par (repOf k) (repOf² k) s) (span-par (repOf k) (repOf² k) s′))
reps-mul-closed k (x , y , z) (x′ , y′ , z′) =
  In-S→InSpan (repOf k) (repOf² k)
    (mm₃ (span-par (repOf k) (repOf² k) (x , y , z)) (span-par (repOf k) (repOf² k) (x′ , y′ , z′)))
    (ΣT 3 (λ a → ΣT 3 (λ b → ((F27-coef x y z a) ⊗ (F27-coef x′ y′ z′ b)) ⊗ₜ tb k a b)) ,
     λ p q → sym (reps-mul-eq k (F27-coef x y z) (F27-coef x′ y′ z′) p q))

-- 双重和交换次序（库里的 sumFin-swap₃ 取系数恒为 T₁）
sumFin-swapᵀ : ∀ (H : Fin 3 → Fin 3 → Trit) →
               sumFin (λ a → sumFin (λ b → H a b)) ≡ sumFin (λ a → sumFin (λ b → H b a))
sumFin-swapᵀ H = trans step1 (trans step2 step3)
  where
  step1 : sumFin (λ a → sumFin (λ b → H a b)) ≡ sumFin (λ a → (sumFin (λ b → H a b)) ⊗ T₁)
  step1 = sumFin-cong (λ a → sym (⊗-identityʳ (sumFin (λ b → H a b))))
  step2 : sumFin (λ a → (sumFin (λ b → H a b)) ⊗ T₁) ≡ sumFin (λ a → sumFin (λ b → (H b a) ⊗ T₁))
  step2 = sumFin-swap₃ 3 3 (λ a b → H b a) (λ _ → T₁)
  step3 : sumFin (λ a → sumFin (λ b → (H b a) ⊗ T₁)) ≡ sumFin (λ a → sumFin (λ b → H b a))
  step3 = sumFin-cong (λ a → sumFin-cong (λ b → ⊗-identityʳ (H b a)))

-- 基元素的乘积交换
basis-prod-comm : ∀ k (u v : Fin 3) p q →
                  mm₃ (F27-basis (repOf k) (repOf² k) u) (F27-basis (repOf k) (repOf² k) v) p q ≡
                  mm₃ (F27-basis (repOf k) (repOf² k) v) (F27-basis (repOf k) (repOf² k) u) p q
basis-prod-comm k u v = mat≡ᵇ-true _ _ (reps-basis-commᵖ k u v)

-- ★ 一份（表里的）乘法交换
reps-mul-comm : ∀ k (c d : Fin 3 → Trit) p q →
                mm₃ (span-par (repOf k) (repOf² k) (c fzero , c (fsuc fzero) , c (fsuc (fsuc fzero))))
                    (span-par (repOf k) (repOf² k) (d fzero , d (fsuc fzero) , d (fsuc (fsuc fzero)))) p q ≡
                mm₃ (span-par (repOf k) (repOf² k) (d fzero , d (fsuc fzero) , d (fsuc (fsuc fzero))))
                    (span-par (repOf k) (repOf² k) (c fzero , c (fsuc fzero) , c (fsuc (fsuc fzero)))) p q
reps-mul-comm k c d p q = trans s1 (trans s2 (trans s3 (trans s4 s5)))
  where
  P : Fin 3 → Fin 3 → Trit
  P a b = mm₃ (F27-basis (repOf k) (repOf² k) a) (F27-basis (repOf k) (repOf² k) b) p q
  s1 : mm₃ (span-par (repOf k) (repOf² k) (c fzero , c (fsuc fzero) , c (fsuc (fsuc fzero))))
          (span-par (repOf k) (repOf² k) (d fzero , d (fsuc fzero) , d (fsuc (fsuc fzero)))) p q ≡
       sumFin (λ a → sumFin (λ b → ((c a) ⊗ (d b)) ⊗ P a b))
  s1 = reps-mul-sum k c d p q
  s2 : sumFin (λ a → sumFin (λ b → ((c a) ⊗ (d b)) ⊗ P a b)) ≡
       sumFin (λ a → sumFin (λ b → ((c b) ⊗ (d a)) ⊗ P b a))
  s2 = sumFin-swapᵀ (λ a b → ((c a) ⊗ (d b)) ⊗ P a b)
  s3 : sumFin (λ a → sumFin (λ b → ((c b) ⊗ (d a)) ⊗ P b a)) ≡
       sumFin (λ a → sumFin (λ b → ((c b) ⊗ (d a)) ⊗ P a b))
  s3 = sumFin-cong (λ a → sumFin-cong (λ b → cong (λ t → ((c b) ⊗ (d a)) ⊗ t) (basis-prod-comm k b a p q)))
  s4 : sumFin (λ a → sumFin (λ b → ((c b) ⊗ (d a)) ⊗ P a b)) ≡
       sumFin (λ a → sumFin (λ b → ((d a) ⊗ (c b)) ⊗ P a b))
  s4 = sumFin-cong (λ a → sumFin-cong (λ b → cong (λ t → t ⊗ P a b) (⊗-comm (c b) (d a))))
  s5 : sumFin (λ a → sumFin (λ b → ((d a) ⊗ (c b)) ⊗ P a b)) ≡
       mm₃ (span-par (repOf k) (repOf² k) (d fzero , d (fsuc fzero) , d (fsuc (fsuc fzero))))
           (span-par (repOf k) (repOf² k) (c fzero , c (fsuc fzero) , c (fsuc (fsuc fzero)))) p q
  s5 = sym (reps-mul-sum k d c p q)

-- 求逆判据的读法
mem-inv?-read-at : ∀ R R2 s (b : Bool) →
                   mat≡ᵇ (span-par R R2 s) (span-par R R2 (T₀ , T₀ , T₀)) ≡ b →
                   (if b then true else any (λ s′ → mat≡ᵇ (mm₃ (span-par R R2 s) (span-par R R2 s′)) I₃) all-trip) ≡ true →
                   (∀ p q → span-par R R2 s p q ≡ T₀) ⊎
                   Σ Trip3 (λ s′ → (s′ ∈ all-trip) ×
                                   (∀ p q → mm₃ (span-par R R2 s) (span-par R R2 s′) p q ≡ I₃ p q))
mem-inv?-read-at R R2 s true eq h = inj₁ (mat≡ᵇ-true _ _ eq)
mem-inv?-read-at R R2 s false eq h =
  inj₂ (out (any-witness all-trip (any⁻ (λ s′ → mat≡ᵇ (mm₃ (span-par R R2 s) (span-par R R2 s′)) I₃)
                                        all-trip (≡true→T h))))
  where
  out : Σ Trip3 (λ s′ → T (mat≡ᵇ (mm₃ (span-par R R2 s) (span-par R R2 s′)) I₃) × s′ ∈ all-trip) →
        Σ Trip3 (λ s′ → (s′ ∈ all-trip) × (∀ p q → mm₃ (span-par R R2 s) (span-par R R2 s′) p q ≡ I₃ p q))
  out (s′ , t , s′∈) = s′ , s′∈ , mat≡ᵇ-true _ _ (T→≡true t)

mem-inv?-read : ∀ R R2 s → mem-inv? R R2 s ≡ true →
                (∀ p q → span-par R R2 s p q ≡ T₀) ⊎
                Σ Trip3 (λ s′ → (s′ ∈ all-trip) ×
                                (∀ p q → mm₃ (span-par R R2 s) (span-par R R2 s′) p q ≡ I₃ p q))
mem-inv?-read R R2 s h =
  mem-inv?-read-at R R2 s (mat≡ᵇ (span-par R R2 s) (span-par R R2 (T₀ , T₀ , T₀))) refl h

-- ★ 一份（表里的）非零元有逆（逆仍在这一份里）
reps-mul-inv : ∀ k s → s ∈ all-trip →
               (∀ p q → span-par (repOf k) (repOf² k) s p q ≡ T₀) ⊎
               Σ Trip3 (λ s′ → InSpan (repOf k) (repOf² k) (span-par (repOf k) (repOf² k) s′) ×
                               (∀ p q → mm₃ (span-par (repOf k) (repOf² k) s)
                                           (span-par (repOf k) (repOf² k) s′) p q ≡ I₃ p q))
reps-mul-inv k s s∈ = out (mem-inv?-read (repOf k) (repOf² k) s (reps-invᵖ k s s∈))
  where
  out : (∀ p q → span-par (repOf k) (repOf² k) s p q ≡ T₀) ⊎
        Σ Trip3 (λ s′ → (s′ ∈ all-trip) ×
                        (∀ p q → mm₃ (span-par (repOf k) (repOf² k) s) (span-par (repOf k) (repOf² k) s′) p q ≡ I₃ p q)) →
        (∀ p q → span-par (repOf k) (repOf² k) s p q ≡ T₀) ⊎
        Σ Trip3 (λ s′ → InSpan (repOf k) (repOf² k) (span-par (repOf k) (repOf² k) s′) ×
                        (∀ p q → mm₃ (span-par (repOf k) (repOf² k) s) (span-par (repOf k) (repOf² k) s′) p q ≡ I₃ p q))
  out (inj₁ z) = inj₁ z
  out (inj₂ (s′ , _ , ei)) = inj₂ (s′ , span-par-self (repOf k) (repOf² k) s′ , ei)

-- ★★ 每一份 S(N)（N 无特征值）对乘法封闭
S-mul-closed : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
               ∀ M M′ → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
               InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M′ →
               InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) (mm₃ M M′)
S-mul-closed a b c d e f g h i nxe M M′ m m′ =
  from (mm₃ M M′) (InSpan-elem-cong (repOf k) (repOf² k) (mm₃ P P′) (mm₃ M M′) eq (reps-mul-closed k s s′))
  where
  cl = copies-classify a b c d e f g h i nxe
  k = proj₁ cl
  to : ∀ M → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
       InSpan (repOf k) (repOf² k) M
  to M m = proj₁ (proj₂ cl M) m
  from : ∀ M → InSpan (repOf k) (repOf² k) M →
         InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M
  from M m = proj₂ (proj₂ cl M) m
  ws = InSpan→In-S (repOf k) (repOf² k) M (to M m)
  ws′ = InSpan→In-S (repOf k) (repOf² k) M′ (to M′ m′)
  s = proj₁ ws
  s′ = proj₁ ws′
  es = proj₂ ws
  es′ = proj₂ ws′
  P = span-par (repOf k) (repOf² k) s
  P′ = span-par (repOf k) (repOf² k) s′
  eq : ∀ p q → mm₃ P P′ p q ≡ mm₃ M M′ p q
  eq p q = mm₃-cong P M P′ M′ p q es es′

-- ★★ 每一份 S(N)（N 无特征值）乘法交换
S-mul-comm : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
             ∀ M M′ → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
             InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M′ →
             ∀ p q → mm₃ M M′ p q ≡ mm₃ M′ M p q
S-mul-comm a b c d e f g h i nxe M M′ m m′ p q = body s s′ es es′
  where
  cl = copies-classify a b c d e f g h i nxe
  k = proj₁ cl
  to : ∀ M → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
       InSpan (repOf k) (repOf² k) M
  to M m = proj₁ (proj₂ cl M) m
  ws = InSpan→In-S (repOf k) (repOf² k) M (to M m)
  ws′ = InSpan→In-S (repOf k) (repOf² k) M′ (to M′ m′)
  s = proj₁ ws
  s′ = proj₁ ws′
  es = proj₂ ws
  es′ = proj₂ ws′
  body : ∀ t t′ → (∀ u v → span-par (repOf k) (repOf² k) t u v ≡ M u v) →
         (∀ u v → span-par (repOf k) (repOf² k) t′ u v ≡ M′ u v) → mm₃ M M′ p q ≡ mm₃ M′ M p q
  body (x , y , z) (x′ , y′ , z′) et et′ =
    trans (mm₃-cong _ _ _ _ p q (λ u v → sym (et u v)) (λ u v → sym (et′ u v)))
          (trans (reps-mul-comm k (F27-coef x y z) (F27-coef x′ y′ z′) p q)
                 (mm₃-cong _ _ _ _ p q et′ et))

-- ★★ 每一份 S(N)（N 无特征值）非零元有逆（逆仍在这一份里）
S-mul-inv : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
            ∀ M → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
            (∀ p q → M p q ≡ T₀) ⊎
            Σ Mat₃ (λ M′ → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M′ ×
                            (∀ p q → mm₃ M M′ p q ≡ I₃ p q))
S-mul-inv a b c d e f g h i nxe M m = out (reps-mul-inv k s s∈)
  where
  cl = copies-classify a b c d e f g h i nxe
  k = proj₁ cl
  to : ∀ M → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
       InSpan (repOf k) (repOf² k) M
  to M m = proj₁ (proj₂ cl M) m
  from : ∀ M → InSpan (repOf k) (repOf² k) M →
         InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M
  from M m = proj₂ (proj₂ cl M) m
  ws = InSpan→In-S (repOf k) (repOf² k) M (to M m)
  s = proj₁ ws
  s∈ : s ∈ all-trip
  s∈ = trip∈all-trip s
  es = proj₂ ws
  P = span-par (repOf k) (repOf² k) s
  out : (∀ p q → P p q ≡ T₀) ⊎
        Σ Trip3 (λ t → InSpan (repOf k) (repOf² k) (span-par (repOf k) (repOf² k) t) ×
                        (∀ p q → mm₃ P (span-par (repOf k) (repOf² k) t) p q ≡ I₃ p q)) →
        (∀ p q → M p q ≡ T₀) ⊎
        Σ Mat₃ (λ M′ → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M′ ×
                        (∀ p q → mm₃ M M′ p q ≡ I₃ p q))
  out (inj₁ z) = inj₁ (λ p q → trans (sym (es p q)) (z p q))
  out (inj₂ (t , mt , ei)) =
    inj₂ (span-par (repOf k) (repOf² k) t ,
          from (span-par (repOf k) (repOf² k) t) mt ,
          λ p q → trans (mm₃-cong M P (span-par (repOf k) (repOf² k) t) (span-par (repOf k) (repOf² k) t) p q
                                (λ u v → sym (es u v)) (λ u v → refl))
                        (ei p q))

--------------------------------------------------------------------------------
-- 6. 每份的成员：24 个非纯量参数给出的成员无特征值、两两不同；3 个纯量成员有特征值
--------------------------------------------------------------------------------

-- 9 个 Trit 参数的函数只看 9 个分量（任意余域；库里 Matrix3DetGF3 的 cong₉ 余域是 Trit）
cong₉′ : {B : Set} (f : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → B) →
         ∀ {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ p₅ q₅ p₆ q₆ p₇ q₇ p₈ q₈ p₉ q₉} →
         p₁ ≡ q₁ → p₂ ≡ q₂ → p₃ ≡ q₃ → p₄ ≡ q₄ → p₅ ≡ q₅ → p₆ ≡ q₆ → p₇ ≡ q₇ → p₈ ≡ q₈ → p₉ ≡ q₉ →
         f p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ ≡ f q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ q₉
cong₉′ f refl refl refl refl refl refl refl refl refl = refl

no-eigᵐ-cong : ∀ M M′ → (∀ p q → M p q ≡ M′ p q) → no-eigᵐ M ≡ no-eigᵐ M′
no-eigᵐ-cong M M′ h =
  cong₉′ noEig (h fzero fzero) (h fzero (fsuc fzero)) (h fzero (fsuc (fsuc fzero)))
              (h (fsuc fzero) fzero) (h (fsuc fzero) (fsuc fzero)) (h (fsuc fzero) (fsuc (fsuc fzero)))
              (h (fsuc (fsuc fzero)) fzero) (h (fsuc (fsuc fzero)) (fsuc fzero))
              (h (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 非纯量参数都在 ns-trip 里；ns-trip 里的参数当然在 all-trip 里
ns∈ : (s : Trip3) → not (scalar? s) ≡ true → s ∈ ns-trip
ns∈ (x , y , z) h = ∈-filterᵇ⁺ (λ t → not (scalar? t)) all-trip h (all-trip-∈ x y z)

ns⊆all-trip : ∀ s → s ∈ ns-trip → s ∈ all-trip
ns⊆all-trip s h = any-filterᵇ⁻ (λ t → not (scalar? t)) all-trip h

-- 参数要么是纯量的（给出 x·I₃），要么在 ns-trip 里
scalar-or-not : (s : Trip3) → (Σ Trit (λ x → s ≡ (x , T₀ , T₀))) ⊎ (s ∈ ns-trip)
scalar-or-not (x , T₀ , T₀) = inj₁ (x , refl)
scalar-or-not (x , T₀ , T₁) = inj₂ (ns∈ (x , T₀ , T₁) refl)
scalar-or-not (x , T₀ , T₂) = inj₂ (ns∈ (x , T₀ , T₂) refl)
scalar-or-not (x , T₁ , z) = inj₂ (ns∈ (x , T₁ , z) refl)
scalar-or-not (x , T₂ , z) = inj₂ (ns∈ (x , T₂ , z) refl)

-- 无特征值的成员都由非纯量参数给出
S-noEig-nonscalar : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
                    ∀ M → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
                    no-eigᵐ M ≡ true →
                    Σ Trip3 (λ s → (s ∈ ns-trip) ×
                                   (∀ p q → span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s p q ≡ M p q))
S-noEig-nonscalar a b c d e f g h i nxe M m hm = out (scalar-or-not s)
  where
  ws = InSpan→In-S (genN a b c d e f g h i) (genN² a b c d e f g h i) M m
  s = proj₁ ws
  es = proj₂ ws
  out : (Σ Trit (λ x → s ≡ (x , T₀ , T₀))) ⊎ (s ∈ ns-trip) →
       Σ Trip3 (λ t → (t ∈ ns-trip) ×
                      (∀ p q → span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) t p q ≡ M p q))
  out (inj₂ s∈) = s , s∈ , es
  out (inj₁ (x , s≡)) = ⊥-elim (bool-false-true (trans (sym mf) (trans (sym mc) hm)))
    where
    e′ : ∀ p q → span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) (x , T₀ , T₀) p q ≡ M p q
    e′ p q =
      subst (λ t → span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) t p q ≡ M p q) s≡ (es p q)
    mc : no-eigᵐ M ≡ no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) (x , T₀ , T₀))
    mc = no-eigᵐ-cong M (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) (x , T₀ , T₀))
                      (λ p q → sym (e′ p q))
    mf : no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) (x , T₀ , T₀)) ≡ false
    mf = not≡true→≡false _ (scalar-eig-all a b c d e f g h i x)

ns-trip-length : length ns-trip ≡ 24
ns-trip-length = refl

all-trip-length : length all-trip ≡ 27
all-trip-length = refl

-- ★★ 每份的成员按参数分：① 非纯量参数给出的成员都无特征值；② 不同参数给出的成员不同；
--     ③ 纯量成员都有特征值；④ 无特征值的成员都由非纯量参数给出（ns-trip 有 24 个元素，见 ns-trip-length）
S-24 : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
       (∀ s → s ∈ ns-trip →
              no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s) ≡ true) ×
       ((∀ s s′ → s ∈ ns-trip → s′ ∈ ns-trip →
                  (∀ p q → span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s p q ≡
                           span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s′ p q) → s ≡ s′) ×
        ((∀ x → not (no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) (x , T₀ , T₀))) ≡ true) ×
         (∀ M → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M → no-eigᵐ M ≡ true →
          Σ Trip3 (λ s → (s ∈ ns-trip) ×
                         (∀ p q → span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s p q ≡ M p q)))))
S-24 a b c d e f g h i nxe =
  nonscalar-no-eig a b c d e f g h i nxe ,
  (λ s s′ s∈ s′∈ eq → span-inj a b c d e f g h i nxe s s′ (ns⊆all-trip s s∈) (ns⊆all-trip s′ s′∈) eq) ,
  (scalar-eig-all a b c d e f g h i , S-noEig-nonscalar a b c d e f g h i nxe)
