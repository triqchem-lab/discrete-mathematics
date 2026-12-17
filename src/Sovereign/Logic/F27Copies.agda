{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.F27Copies
-- 嵌入 M₃(F₃) 的 F₂₇：S(N) = { x·I + y·N + z·N² | x, y, z ∈ F₃ }，N 没有 F₃ 特征值；这样的集合共 144 个。
--
-- 数学背景
--   3×3 GF(3) 矩阵里没有 F₃ 特征值的有 3456 个（Logic.OrbitCount27.noEigCount-3456）。
--   对其中每个 N 记 S(N) = { x·I + y·N + z·N² }，共 27 个矩阵（按参数计）。
--   本件在内核里对闭项算出的是下面三条：
--     · ★ copies-144：无特征值、并且「S(N) 的 24 个非纯量元里按位最小的那个就是 N 自己」的 N 恰有 144 个；
--     · ★ ok-gen-all：每个无特征值的 N，24 个非纯量元都无特征值、27 个成员两两不同、
--       N 与 N² 落在 S(rep N) 里、(rep N)² 落在 S(N) 里（rep N 是上述按位最小的那个）；
--     · §4：库里那一份（Algebra.LinearAlgebra.Matrix3F27GF3 的 N₃）的平方、乘法封闭、交换、求逆、无特征值。
--   [直觉·未进内核：由这三条加 S(·) 的线性性可得「S(N) = S(rep N)」，于是 144 就是互不相同的 S(N) 的个数，
--    每份恰含 24 个无特征值元。缺的是 span-par 的加法 / 数乘引理，以及从布尔事实到命题的翻译。]
--
-- 诚实边界
--   · 只到布尔层。in-span? 为 true 的意思是「成员搜索找到了一个参数，使等式逐位成立」（单边）；
--     sep-distinct 为 true 的意思是「按 9 个位置逐层分桶后，每桶至多一个参数」（单边）。
--     两者为 false 时本件不作任何断言。
--   · 「144 份」在这里的准确含义是 copies-144 所述的计数；把它读成「互不相同的 S(N) 的个数」要用上面那条
--     [直觉·未进内核]。
--   · 不涉及与 GF27 的同构：GF27.agda 的 α 满足 α³ = α + 2·1（GF27.frobenius-alpha），
--     M40 的 N₃ 满足 N³ = N + I（★ N₃-cube），是不同的三次式。
--   · 只用了 mm₃ 的定义；没有用（库里也没有）3×3 矩阵乘法的结合律 / 分配律。
--
-- 写法上的两个实测事实（2026-12-16，微基准存放在 engineering/kernel_checks/probe-27-bridge/kernel-eval/）
--   · 内核归约 let 绑定 / 函数实参 / 重复子项 / 列表元素时不共享求值：同一个昂贵子项出现几次就算几遍
--     （微基准 gen_share.py，N = 119993：零开销基线 1.01 秒，只算一次 1.20 秒，四种写法各引用四次 1.67–1.79 秒，
--     折合 3.5–4.2 个单位；若共享应为 1 个单位）。所以这里不把任何昂贵结果「先存后用」。
--     成本读数（2026-12-16，依赖的接口文件已在 _build/ 里）：完整编译 1 分 07 秒；
--     去掉两条全枚举的探针 9.8 秒。
--   · 递归的累加器若是没求值的表达式，上一步每读它一个分量就把它重算一遍，24 层叠成指数级
--     （一版探针因此被杀，exit=137）。所以 pick-min 每步用 with 把比较结果定型，
--     累加器始终是参数表里的字面三元组。
--
-- 复用（先查后写）：Matrix3DetGF3 的 Mat₃ / I₃；TensorRankTransportGF3 的 mm₃；
--   Matrix3F27GF3 的 N₃ / N²₃ / par-val；OrbitCount27 的 mk / noEig；MatrixEnum27 的 sumMat₃；
--   PlaneEig27 的 decAllTrit / decAllTrit⁸；Relation27 的 decBoolEq / isYes-holds；
--   Base.Trit 的 tritToFin3；HammingMetric 的 bool→ℕ；TritStdlibRing 的 _≟ₜ_。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.F27Copies where

open import Data.Nat using (ℕ; _<ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List using (List; []; _∷_; map; foldr; concatMap; allFin; filterᵇ)
open import Data.Bool.ListAction using (all; any)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (all?)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; isYes)
open import Relation.Nullary.Decidable.Core using (_→?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; tritToFin3)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (_≟ₜ_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3 using (N₃; N²₃; par-val)
open import Sovereign.Synthesis.NumberTheory.HammingMetric using (bool→ℕ)
open import Sovereign.Logic.OrbitCount27 using (mk; noEig)
open import Sovereign.Logic.MatrixEnum27 using (sumMat₃)
open import Sovereign.Logic.PlaneEig27 using (decAllTrit; decAllTrit⁸)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)

--------------------------------------------------------------------------------
-- 1. 定义
--------------------------------------------------------------------------------

-- S(N) 的参数：(x , y , z) 对应 x·I + y·N + z·N²
Trip3 : Set
Trip3 = Trit × Trit × Trit

all-trit : List Trit
all-trit = T₀ ∷ T₁ ∷ T₂ ∷ []

all-trip : List Trip3
all-trip =
  concatMap (λ x → concatMap (λ y → map (λ z → x , y , z) all-trit) all-trit) all-trit

-- 纯量参数：y = z = 0，给出 x·I
scalar? : Trip3 → Bool
scalar? (x , T₀ , T₀) = true
scalar? (x , T₀ , T₁) = false
scalar? (x , T₀ , T₂) = false
scalar? (x , T₁ , z) = false
scalar? (x , T₂ , z) = false

-- 24 个非纯量参数
ns-trip : List Trip3
ns-trip = filterᵇ (λ s → not (scalar? s)) all-trip

-- 9 个位置，按行读
all-pos : List (Fin 3 × Fin 3)
all-pos = concatMap (λ i → map (λ j → i , j) (allFin 3)) (allFin 3)

infix 4 _≡ₜᵇ_
_≡ₜᵇ_ : Trit → Trit → Bool
a ≡ₜᵇ b = isYes (a ≟ₜ b)

mat≡ᵇ : Mat₃ → Mat₃ → Bool
mat≡ᵇ A B = all (λ p → (A (proj₁ p) (proj₂ p)) ≡ₜᵇ (B (proj₁ p) (proj₂ p))) all-pos

-- S(N) 的成员。N² 作为参数传入：本件里它总以 mm₃ N N 的形式出现。
span-par : Mat₃ → Mat₃ → Trip3 → Mat₃
span-par N N2 (x , y , z) i j = (x ⊗ I₃ i j) ⊕ ((y ⊗ N i j) ⊕ (z ⊗ N2 i j))

-- span-par 与 M40 的 par-val 逐位相同（定义展开即得）
span-par≡par-val : ∀ x y z i j → span-par N₃ N²₃ (x , y , z) i j ≡ par-val x y z i j
span-par≡par-val x y z i j = refl

-- 没有 F₃ 特征值（OrbitCount27.noEig 的逐位读法）
no-eigᵐ : Mat₃ → Bool
no-eigᵐ N =
  noEig (N fzero fzero) (N fzero (fsuc fzero)) (N fzero (fsuc (fsuc fzero)))
        (N (fsuc fzero) fzero) (N (fsuc fzero) (fsuc fzero)) (N (fsuc fzero) (fsuc (fsuc fzero)))
        (N (fsuc (fsuc fzero)) fzero) (N (fsuc (fsuc fzero)) (fsuc fzero))
        (N (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 按位字典序：先比 (0,0)，相等再比 (0,1)，……
infix 4 _<ₜᵇ_
_<ₜᵇ_ : Trit → Trit → Bool
a <ₜᵇ b = (toℕ (tritToFin3 a)) <ᵇ (toℕ (tritToFin3 b))

lex<ᵇ : List (Trit × Trit) → Bool
lex<ᵇ [] = false
lex<ᵇ ((a , b) ∷ l) = if a <ₜᵇ b then true else if a ≡ₜᵇ b then lex<ᵇ l else false

mat<ᵇ : Mat₃ → Mat₃ → Bool
mat<ᵇ M M′ = lex<ᵇ (map (λ p → M (proj₁ p) (proj₂ p) , M′ (proj₁ p) (proj₂ p)) all-pos)

-- 成员搜索：按 9 个位置逐位筛参数，剩下的候选再做整矩阵比较（单边）
in-span? : Mat₃ → Mat₃ → Mat₃ → Bool
in-span? N N2 M =
  any (λ s → mat≡ᵇ (span-par N N2 s) M)
      (foldr (λ p cands →
                filterᵇ (λ s → (span-par N N2 s (proj₁ p) (proj₂ p)) ≡ₜᵇ (M (proj₁ p) (proj₂ p))) cands)
             all-trip all-pos)

at-most-1 : {A : Set} → List A → Bool
at-most-1 [] = true
at-most-1 (x ∷ []) = true
at-most-1 (x ∷ y ∷ l) = false

-- 分桶：用一串取值把列表逐层分开，每桶至多一个就算「两两不同」（单边）
sep-distinct : {A : Set} → List (A → Trit) → List A → Bool
sep-distinct [] l = at-most-1 l
sep-distinct (k ∷ ks) l =
  if at-most-1 l then true else
  all (λ v → sep-distinct ks (filterᵇ (λ s → (k s) ≡ₜᵇ v) l)) all-trit

-- S(N) 的 27 个成员两两不同（单边）
span-distinct? : Mat₃ → Mat₃ → Bool
span-distinct? N N2 =
  sep-distinct (map (λ p s → span-par N N2 s (proj₁ p) (proj₂ p)) all-pos) all-trip

-- 代表元的参数：24 个非纯量元中按位最小的那个。
-- 每一步先用 with 把「s 是否小于当前最小 acc」一次定型；acc 始终是参数表里的字面三元组。
pick-min : Mat₃ → Mat₃ → Trip3 → List Trip3 → Trip3
pick-min N N2 acc [] = acc
pick-min N N2 acc (s ∷ l) with mat<ᵇ (span-par N N2 s) (span-par N N2 acc)
... | true  = pick-min N N2 s l
... | false = pick-min N N2 acc l

-- 初值取 (0 , 0 , 1)，即 N² 自己（它是 24 个非纯量元之一）
span-rep-param : Mat₃ → Mat₃ → Trip3
span-rep-param N N2 = pick-min N N2 (T₀ , T₀ , T₁) ns-trip

span-rep : Mat₃ → Mat₃ → Mat₃
span-rep N N2 = span-par N N2 (span-rep-param N N2)

-- N 自己就是代表元？
is-rep : Mat₃ → Mat₃ → Bool
is-rep N N2 with span-rep-param N N2
... | (x , y , z) = mat≡ᵇ (span-par N N2 (x , y , z)) N

-- 逐生成元事实（N 无特征值时）：
--   24 个非纯量元都无特征值 ∧ 27 个成员两两不同 ∧ N、N² ∈ S(rep N) ∧ (rep N)² ∈ S(N)
ok-gen : Mat₃ → Mat₃ → Bool
ok-gen N N2 with span-rep-param N N2
... | (x , y , z) =
  let R  = span-par N N2 (x , y , z)
      R2 = mm₃ R R
  in all (λ s → no-eigᵐ (span-par N N2 s)) ns-trip ∧
     span-distinct? N N2 ∧
     in-span? R R2 N ∧ in-span? R R2 N2 ∧ in-span? N N2 R2

--------------------------------------------------------------------------------
-- 2. 计数：自身就是代表元的无特征值矩阵
--------------------------------------------------------------------------------

rep-flag : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Bool
rep-flag a b c d e f g h i =
  noEig a b c d e f g h i ∧
  is-rep (mk a b c d e f g h i) (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i))

copies : ℕ
copies = sumMat₃ (λ a b c d e f g h i → bool→ℕ (rep-flag a b c d e f g h i))

-- ★ 144（内核对 3⁹ = 19,683 个矩阵逐个判定）
copies-144 : copies ≡ 144
copies-144 = refl

--------------------------------------------------------------------------------
-- 3. 逐生成元事实对全部无特征值矩阵成立
--------------------------------------------------------------------------------

decAllTrit⁹ :
  (P : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Set) →
  (∀ a b c d e f g h i → Dec (P a b c d e f g h i)) →
  Dec (∀ a b c d e f g h i → P a b c d e f g h i)
decAllTrit⁹ P P? =
  decAllTrit (λ a → ∀ (b c d e f g h i : Trit) → P a b c d e f g h i)
    (λ a → decAllTrit⁸ (λ b c d e f g h i → P a b c d e f g h i)
                        (λ b c d e f g h i → P? a b c d e f g h i))

OkP : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Set
OkP a b c d e f g h i =
  noEig a b c d e f g h i ≡ true →
  ok-gen (mk a b c d e f g h i) (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i)) ≡ true

okP? : ∀ a b c d e f g h i → Dec (OkP a b c d e f g h i)
okP? a b c d e f g h i =
  decBoolEq (noEig a b c d e f g h i) true →?
  decBoolEq (ok-gen (mk a b c d e f g h i) (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i))) true

-- ★（内核对 3⁹ 个矩阵逐个判定；只对无特征值的 3456 个算 ok-gen）
ok-gen-all : ∀ a b c d e f g h i → OkP a b c d e f g h i
ok-gen-all = isYes-holds (decAllTrit⁹ OkP okP?) refl

--------------------------------------------------------------------------------
-- 4. 库里那一份：Matrix3F27GF3 的 F27 = { x·I + y·N₃ + z·N²₃ }
--------------------------------------------------------------------------------

-- 库里那一份的 27 个成员
F27-members : List Mat₃
F27-members = map (span-par N₃ N²₃) all-trip

-- ★ M40 手写的 N²₃ 就是库里的乘法 mm₃ N₃ N₃（逐位；M40 头注只写了「N² = N·N」）
N²₃-square : isYes (all? λ i → all? λ j → mm₃ N₃ N₃ i j ≟ₜ N²₃ i j) ≡ true
N²₃-square = refl

-- ★ N₃³ = N₃ + I（x³ + 2x + 2 = 0 的友矩阵）
N₃-cube : isYes (all? λ i → all? λ j → mm₃ N²₃ N₃ i j ≟ₜ ((N₃ i j) ⊕ (I₃ i j))) ≡ true
N₃-cube = refl

-- ★ 乘法封闭（27 × 27 = 729 个乘积逐个搜索）
F27-closed : all (λ M → all (λ M′ → in-span? N₃ N²₃ (mm₃ M M′)) F27-members) F27-members ≡ true
F27-closed = refl

-- ★ 乘法交换
F27-comm : all (λ M → all (λ M′ → mat≡ᵇ (mm₃ M M′) (mm₃ M′ M)) F27-members) F27-members ≡ true
F27-comm = refl

-- ★ 非零元的逆仍在其中
F27-inv :
  all (λ M → if mat≡ᵇ M (span-par N₃ N²₃ (T₀ , T₀ , T₀)) then true
             else any (λ M′ → mat≡ᵇ (mm₃ M M′) I₃) F27-members)
      F27-members ≡ true
F27-inv = refl

-- ★ 24 个非纯量元全部无特征值
F27-nonscalar-noEig : all (λ s → no-eigᵐ (span-par N₃ N²₃ s)) ns-trip ≡ true
F27-nonscalar-noEig = refl

-- 纯量元 x·I 有特征值 x：三个都算出来
F27-scalar-eig : all (λ x → not (no-eigᵐ (span-par N₃ N²₃ (x , T₀ , T₀)))) all-trit ≡ true
F27-scalar-eig = refl

-- N₃ 自己无特征值（它是 (0 , 1 , 0) 这个非纯量参数给出的成员）
N₃-no-eig : no-eigᵐ N₃ ≡ true
N₃-no-eig = refl
