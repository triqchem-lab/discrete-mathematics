{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.F27Gen
-- F27Copies 的一般 N：逐生成元事实的命题化（第②步的 ②-1）。
--
-- 数学背景
--   对没有 F₃ 特征值的 N 记 S(N) = { x·I + y·N + z·N² }，rep N 是 S(N) 的 24 个非纯量元里按位最小的那个
--   （F27Copies 的 span-rep）。F27Copies 的 ★ ok-gen-all 说 ok-gen N N² ≡ true 对全部无特征值的 N 成立，
--   但读不出它的合取项（kernel-eval/ShapeOkGen.agda）。本件把五个合取项用 span-rep 显式写成单独的 Bool 命题
--   GenP，重新全枚举一遍（3⁹ 个矩阵），再经 F27Span 的桥读成命题：
--     · ★ gen-all：对全部无特征值的 N，GenP 的五个分量都为 true；
--     · ★★ N-in-S-rep / N²-in-S-rep / R²-in-S-N：N 与 N² 落在 S(rep N) 里，(rep N)² 落在 S(N) 里
--       （库里的 inSpan，M25 的口径）；
--     · nonscalar-no-eig：对全部无特征值的 N，S(N) 的每个非纯量元都无特征值（逐个成员，仍是 Bool 等式）；
--     · scalar-eig-all：对全部 N 与全部 x，纯量元 x·I 有特征值。
--   [直觉·未进内核：由前三条加 par 的线性组合可得 S(N) = S(rep N)，于是 144 是互不相同的 S(N) 的个数，
--    每份恰含 24 个无特征值元。缺的是 par 的三项线性组合引理与 sep-distinct 的可靠性。]
--
-- 诚实边界
--   · gen-all 的前两个分量仍是 Bool 等式：「24 个非纯量元都无特征值」是 all … ≡ true，「27 个成员两两不同」
--     是判据 span-distinct? ≡ true（单边）。后者读成命题要用 sep-distinct 的可靠性，还没做。
--   · 这里的 rep N 只在「无特征值」的前提下有意义：去掉前提，第三个分量对 10,092 个矩阵是假的
--     （Python 全枚举 19683 个）。
--   · 第五个分量对全部 19,683 个矩阵都成立（Python 全枚举；我的理解是 F₃[N] 本来就是环，这一点没有进内核），
--     本件只对无特征值的 N 验。
--
-- 成本读数（2026-12-16，依赖的接口文件已在 _build/ 里）：完整检查 1 分 37 秒（不带写接口）。
--   gen-all 里代表元参数在每个 N 上要算 8 遍（内核不共享求值：R 出现 2 次、R² 出现 4 次，每个 R² 里又有 2 个 R）。
--   探针 kernel-eval/GenConj.agda 只枚举第 3 个分量，29 秒。

-- 复用（先查后写）：mk / noEig（OrbitCount27）、mm₃（TensorRankTransportGF3）、span-par / span-rep / in-span? /
--   span-distinct? / no-eigᵐ / ns-trip / decAllTrit⁹（F27Copies）、decAllTrit（PlaneEig27）、
--   decBoolEq / isYes-holds（Relation27）、_→?_ / _×?_（stdlib Relation.Nullary.Decidable.Core）、
--   InSpan / in-span?→InSpan / lookup-all / T→≡true（F27Span）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.F27Gen where

open import Data.Bool using (Bool; true; not)
open import Data.Bool.ListAction using (all)
open import Data.List using (List)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable.Core using (_→?_; _×?_)

open import Sovereign.Base.Trit using (Trit; T₀)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.OrbitCount27 using (mk; noEig)
open import Sovereign.Logic.PlaneEig27 using (decAllTrit)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.F27Copies
  using (Trip3; ns-trip; span-par; span-rep; in-span?; span-distinct?; no-eigᵐ; decAllTrit⁹)
open import Sovereign.Logic.F27Span using (InSpan; in-span?→InSpan; lookup-all; T→≡true)

--------------------------------------------------------------------------------
-- 1. N、N²、rep N、(rep N)²
--------------------------------------------------------------------------------

-- 9 个 Trit 的参数（mk / noEig / decAllTrit⁹ 都吃这种参数）
Trit⁹→ : ∀ {a} (A : Set a) → Set a
Trit⁹→ A = Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → A

-- 把矩阵上的函数抬到 9 个参数上
lift₁ : (Mat₃ → Mat₃) → Trit⁹→ Mat₃ → Trit⁹→ Mat₃
lift₁ φ u a b c d e f g h i = φ (u a b c d e f g h i)

genN : Trit⁹→ Mat₃
genN = mk

genN² : Trit⁹→ Mat₃
genN² = lift₁ (λ N → mm₃ N N) genN

genR : Trit⁹→ Mat₃
genR = lift₁ (λ N → span-rep N (mm₃ N N)) genN

genR² : Trit⁹→ Mat₃
genR² = lift₁ (λ R → mm₃ R R) genR

--------------------------------------------------------------------------------
-- 2. 五个合取项（显式写出）与全枚举
--------------------------------------------------------------------------------

-- F27Copies.ok-gen 的五个合取项，代表元参数取 span-rep
GenP : Trit⁹→ Set
GenP a b c d e f g h i =
  let N  = genN a b c d e f g h i
      N2 = genN² a b c d e f g h i
      R  = genR a b c d e f g h i
      R2 = genR² a b c d e f g h i
  in noEig a b c d e f g h i ≡ true →
     -- ① 24 个非纯量元都无特征值
     (all (λ s → no-eigᵐ (span-par N N2 s)) ns-trip ≡ true) ×
     -- ② 27 个成员两两不同（布尔判据）
     (span-distinct? N N2 ≡ true) ×
     -- ③ N 落在 S(rep N) 里
     (in-span? R R2 N ≡ true) ×
     -- ④ N² 落在 S(rep N) 里
     (in-span? R R2 N2 ≡ true) ×
     -- ⑤ (rep N)² 落在 S(N) 里
     (in-span? N N2 R2 ≡ true)

genP? : ∀ a b c d e f g h i → Dec (GenP a b c d e f g h i)
genP? a b c d e f g h i =
  let N      = genN a b c d e f g h i
      N2     = genN² a b c d e f g h i
      R      = genR a b c d e f g h i
      R2     = genR² a b c d e f g h i
      is-true = λ (u : Bool) → decBoolEq u true
  in decBoolEq (noEig a b c d e f g h i) true →?
     (is-true (all (λ s → no-eigᵐ (span-par N N2 s)) ns-trip) ×?
     (is-true (span-distinct? N N2) ×?
     (is-true (in-span? R R2 N) ×?
     (is-true (in-span? R R2 N2) ×?
      is-true (in-span? N N2 R2)))))

-- ★ 对全部无特征值的 N，五个分量都成立（内核对 3⁹ 个矩阵逐个判定）
gen-all : ∀ a b c d e f g h i → GenP a b c d e f g h i
gen-all = isYes-holds (decAllTrit⁹ GenP genP?) refl

--------------------------------------------------------------------------------
-- 3. 读成命题
--------------------------------------------------------------------------------

-- 五个分量的具名读法。类型都显式写出：第一稿靠数投影的层数取分量，数错了一层，
-- 内核报「两个 isYes … 的类型不相同」才看出来（2026-12-16）。
-- ① 24 个非纯量元都无特征值（Bool 等式）
gen-part1 : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
            all (λ s → no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s))
                ns-trip ≡ true
gen-part1 a b c d e f g h i nxe = proj₁ (gen-all a b c d e f g h i nxe)

-- ② 27 个成员两两不同（布尔判据）
gen-part2 : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
            span-distinct? (genN a b c d e f g h i) (genN² a b c d e f g h i) ≡ true
gen-part2 a b c d e f g h i nxe = proj₁ (proj₂ (gen-all a b c d e f g h i nxe))

-- ③ N 落在 S(rep N) 里（布尔判据）
gen-part3 : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
            in-span? (genR a b c d e f g h i) (genR² a b c d e f g h i) (genN a b c d e f g h i) ≡ true
gen-part3 a b c d e f g h i nxe = proj₁ (proj₂ (proj₂ (gen-all a b c d e f g h i nxe)))

-- ④ N² 落在 S(rep N) 里（布尔判据）
gen-part4 : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
            in-span? (genR a b c d e f g h i) (genR² a b c d e f g h i) (genN² a b c d e f g h i) ≡ true
gen-part4 a b c d e f g h i nxe = proj₁ (proj₂ (proj₂ (proj₂ (gen-all a b c d e f g h i nxe))))

-- ⑤ (rep N)² 落在 S(N) 里（布尔判据）
gen-part5 : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
            in-span? (genN a b c d e f g h i) (genN² a b c d e f g h i) (genR² a b c d e f g h i) ≡ true
gen-part5 a b c d e f g h i nxe = proj₂ (proj₂ (proj₂ (proj₂ (gen-all a b c d e f g h i nxe))))

-- ★★ N 落在 S(rep N) 里
N-in-S-rep : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
             InSpan (genR a b c d e f g h i) (genR² a b c d e f g h i) (genN a b c d e f g h i)
N-in-S-rep a b c d e f g h i nxe =
  in-span?→InSpan (genR a b c d e f g h i) (genR² a b c d e f g h i) (genN a b c d e f g h i)
    (gen-part3 a b c d e f g h i nxe)

-- ★★ N² 落在 S(rep N) 里
N²-in-S-rep : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
              InSpan (genR a b c d e f g h i) (genR² a b c d e f g h i) (genN² a b c d e f g h i)
N²-in-S-rep a b c d e f g h i nxe =
  in-span?→InSpan (genR a b c d e f g h i) (genR² a b c d e f g h i) (genN² a b c d e f g h i)
    (gen-part4 a b c d e f g h i nxe)

-- ★★ (rep N)² 落在 S(N) 里
R²-in-S-N : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
            InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) (genR² a b c d e f g h i)
R²-in-S-N a b c d e f g h i nxe =
  in-span?→InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) (genR² a b c d e f g h i)
    (gen-part5 a b c d e f g h i nxe)

-- 对单个成员：非纯量参数 s 给出的成员无特征值（Bool 等式，对任意 s ∈ ns-trip）
nonscalar-no-eig : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
                   ∀ s → s ∈ ns-trip →
                   no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s) ≡ true
nonscalar-no-eig a b c d e f g h i nxe s s∈ =
  T→≡true (lookup-all (λ t → no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) t))
                      ns-trip (gen-part1 a b c d e f g h i nxe) s s∈)

-- 纯量元 x·I 有特征值 x：对全部 N 与全部 x（内核逐个判定）
scalar-eig-all : ∀ a b c d e f g h i x →
                 not (no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) (x , T₀ , T₀))) ≡ true
scalar-eig-all =
  isYes-holds
    (decAllTrit⁹ (λ a b c d e f g h i → ∀ x →
                    not (no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) (x , T₀ , T₀))) ≡ true)
                 (λ a b c d e f g h i →
                    decAllTrit (λ x →
                        not (no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) (x , T₀ , T₀))) ≡ true)
                      (λ x → decBoolEq
                        (not (no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) (x , T₀ , T₀))))
                        true)))
    refl
