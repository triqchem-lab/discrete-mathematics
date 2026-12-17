{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.TransInv27
-- 平移不变的 27×27 关系由它的差集决定：≅ (State27 → Bool)，共 2^27 个。
--
-- 数学背景
--   State27 = GF(3)^3 是加法群。关系 R 平移不变指 R(s+u, t+u) = R(s, t)（u 任意）。
--   这样的关系恰是「差集关系」：取 D ⊆ GF(3)^3，令 R_D(s,t) = D(t − s)。
--   于是  平移不变关系 ↔ GF(3)^3 的子集 ↔ State27 → Bool，个数 2^27。
--
-- 本件
--   1. State27 上的加法群结构 origin27 / add27 / neg27。State27 本身没有加法
--      （T6CayleyVec 只有单坐标步进 updAt），这里沿 State27 ↔ GF27 的双射定义，
--      群律用「st27-toGF 单射 + GF27 的五条群律」搬运；GF27 侧只补两条小引理。
--   2. ★ sub27-shift        : (t + u) − (s + u) ≡ t − s（平移不改变差）。
--   3. ★ diffRel27-invariant: 差集关系 R_D 平移不变。
--   4. ★ trans-inv-classify : 平移不变的 R 等于由它自己的差集造出的关系（**表层面**相等），
--      即平移不变关系由原点那一行 relDiff27 R = R(0, ·) 决定。
--   5. ★ relDiff27-diffRel27: 另一个方向的往返（逐点）。
--   6. 计数：State27 → Bool ≅ Fin (2^27)（stateFunToFin / finToStateFun 的两个往返）。
--
-- 诚实边界
--   · 没有把 3–5 打包成「{R ∈ Rel27 × 平移不变} ≅ State27 → Bool」的等价记录；
--     三条合起来就是这个双射，但 Σ 类型上的等式没有做。
--   · 「Frobenius 不变」那一层（再作用 frob27 不变，≅ Orbit11 → Bool，2^11 个）不在本件。
--
-- 复用（先查后写）：GF27 的 +gf27-comm / assoc / identityˡ / identityʳ / inverse、cong-+27、
--   cong-triple、negate-⊕ 与等式推理组合子；State27 的 st27-toGF / gfTo-st27 及往返；
--   Relation27 的 rel27-from-pred-lookup；Rel27Algebra 的 rel27-ext；
--   Rel27Count 的 boolToFin / finToBool / funToFin-cong；stdlib 的 funToFin / finToFun。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.TransInv27 where

open import Data.Nat using (ℕ; _^_)
open import Data.Bool using (Bool)
open import Data.Product using (_,_)
open import Data.Fin using (Fin)
open import Data.Fin.Base using (funToFin; finToFun)
open import Data.Fin.Properties using (funToFin-finToFin; finToFun-funToFin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym)

open import Sovereign.Base.Trit using (fin3ToTrit; tr-to-f3-to-tr; _⊕_; negate)
open import Sovereign.Algebra.FieldTower.GF27
  using (GF27; _+gf27_; negate27; gf27-zero;
         +gf27-comm; +gf27-assoc; +gf27-identityˡ; +gf27-identityʳ; +gf27-inverse;
         cong-+27; cong-triple; negate-⊕; begin_; _≡⟨_⟩_; _∎)
open import Sovereign.Logic.State27
  using (State27; st27-toGF; gfTo-st27; gfTo-st27-toGF;
         st27-code; st27-decode; st27-decode-code; st27-code-decode)
open import Sovereign.Logic.Relation27
  using (Rel27; rel27-lookup; rel27-from-pred; rel27-from-pred-lookup)
open import Sovereign.Logic.Rel27Algebra using (rel27-ext)
open import Sovereign.Logic.Rel27Count
  using (boolToFin; finToBool; fin-bool-round; bool-fin-round; funToFin-cong)

--------------------------------------------------------------------------------
-- 1. State27 上的加法群（从 GF27 搬运）
--------------------------------------------------------------------------------

origin27 : State27
origin27 = gfTo-st27 gf27-zero

add27 : State27 → State27 → State27
add27 s t = gfTo-st27 (st27-toGF s +gf27 st27-toGF t)

neg27 : State27 → State27
neg27 s = gfTo-st27 (negate27 (st27-toGF s))

-- 搬运用的两条：st27-toGF 保持运算，且是单射。
-- （State27 的往返引理按论域分：gfTo-st27-toGF 作用在 State27 上，st27-toGF-gfTo 作用在 GF27 上。）
st27-toGF-inj : ∀ s t → st27-toGF s ≡ st27-toGF t → s ≡ t
st27-toGF-inj s t e =
  trans (sym (gfTo-st27-toGF s)) (trans (cong gfTo-st27 e) (gfTo-st27-toGF t))

-- st27-toGF 按三元组做模式匹配，对抽象变量不归约；所以这两条也照 State27.agda 证往返的办法，
-- 对三元组做模式匹配、逐分量用 tr-to-f3-to-tr（Trit → Fin 3 → Trit）。
st27-toGF-origin27 : st27-toGF origin27 ≡ gf27-zero
st27-toGF-origin27 = refl

st27-toGF-add27 : ∀ s t → st27-toGF (add27 s t) ≡ st27-toGF s +gf27 st27-toGF t
st27-toGF-add27 (a , b , c) (d , e , f) =
  cong-triple (tr-to-f3-to-tr (fin3ToTrit a ⊕ fin3ToTrit d))
              (tr-to-f3-to-tr (fin3ToTrit b ⊕ fin3ToTrit e))
              (tr-to-f3-to-tr (fin3ToTrit c ⊕ fin3ToTrit f))

st27-toGF-neg27 : ∀ s → st27-toGF (neg27 s) ≡ negate27 (st27-toGF s)
st27-toGF-neg27 (a , b , c) =
  cong-triple (tr-to-f3-to-tr (negate (fin3ToTrit a)))
              (tr-to-f3-to-tr (negate (fin3ToTrit b)))
              (tr-to-f3-to-tr (negate (fin3ToTrit c)))

-- GF27 侧两条小引理（库里有 +gf27 的五条群律，按名字检索没有这两条）。
-- 取负对加法的分配。
negate27-add : ∀ x y → negate27 (x +gf27 y) ≡ negate27 x +gf27 negate27 y
negate27-add (a , b , c) (d , e , f) =
  cong-triple (negate-⊕ a d) (negate-⊕ b e) (negate-⊕ c f)

-- 右消去：x + z − z ≡ x。
gf27-cancel : ∀ x z → (x +gf27 z) +gf27 negate27 z ≡ x
gf27-cancel x z =
  begin
    (x +gf27 z) +gf27 negate27 z
  ≡⟨ +gf27-assoc x z (negate27 z) ⟩
    x +gf27 (z +gf27 negate27 z)
  ≡⟨ cong (λ w → x +gf27 w) (+gf27-inverse z) ⟩
    x +gf27 gf27-zero
  ≡⟨ +gf27-identityʳ x ⟩
    x
  ∎

-- 群律（每条都是「两边经 st27-toGF 后用 GF27 的对应律」）。
add27-comm : ∀ s t → add27 s t ≡ add27 t s
add27-comm s t = st27-toGF-inj (add27 s t) (add27 t s) (
  begin
    st27-toGF (add27 s t)
  ≡⟨ st27-toGF-add27 s t ⟩
    st27-toGF s +gf27 st27-toGF t
  ≡⟨ +gf27-comm (st27-toGF s) (st27-toGF t) ⟩
    st27-toGF t +gf27 st27-toGF s
  ≡⟨ sym (st27-toGF-add27 t s) ⟩
    st27-toGF (add27 t s)
  ∎)

add27-assoc : ∀ s t u → add27 (add27 s t) u ≡ add27 s (add27 t u)
add27-assoc s t u = st27-toGF-inj (add27 (add27 s t) u) (add27 s (add27 t u)) (
  begin
    st27-toGF (add27 (add27 s t) u)
  ≡⟨ st27-toGF-add27 (add27 s t) u ⟩
    st27-toGF (add27 s t) +gf27 st27-toGF u
  ≡⟨ cong-+27 (st27-toGF-add27 s t) refl ⟩
    (st27-toGF s +gf27 st27-toGF t) +gf27 st27-toGF u
  ≡⟨ +gf27-assoc (st27-toGF s) (st27-toGF t) (st27-toGF u) ⟩
    st27-toGF s +gf27 (st27-toGF t +gf27 st27-toGF u)
  ≡⟨ cong-+27 refl (sym (st27-toGF-add27 t u)) ⟩
    st27-toGF s +gf27 st27-toGF (add27 t u)
  ≡⟨ sym (st27-toGF-add27 s (add27 t u)) ⟩
    st27-toGF (add27 s (add27 t u))
  ∎)

add27-identityˡ : ∀ s → add27 origin27 s ≡ s
add27-identityˡ s = st27-toGF-inj (add27 origin27 s) s (
  begin
    st27-toGF (add27 origin27 s)
  ≡⟨ st27-toGF-add27 origin27 s ⟩
    st27-toGF origin27 +gf27 st27-toGF s
  ≡⟨ cong-+27 st27-toGF-origin27 refl ⟩
    gf27-zero +gf27 st27-toGF s
  ≡⟨ +gf27-identityˡ (st27-toGF s) ⟩
    st27-toGF s
  ∎)

add27-identityʳ : ∀ s → add27 s origin27 ≡ s
add27-identityʳ s = st27-toGF-inj (add27 s origin27) s (
  begin
    st27-toGF (add27 s origin27)
  ≡⟨ st27-toGF-add27 s origin27 ⟩
    st27-toGF s +gf27 st27-toGF origin27
  ≡⟨ cong-+27 refl st27-toGF-origin27 ⟩
    st27-toGF s +gf27 gf27-zero
  ≡⟨ +gf27-identityʳ (st27-toGF s) ⟩
    st27-toGF s
  ∎)

add27-inverseʳ : ∀ s → add27 s (neg27 s) ≡ origin27
add27-inverseʳ s = st27-toGF-inj (add27 s (neg27 s)) origin27 (
  begin
    st27-toGF (add27 s (neg27 s))
  ≡⟨ st27-toGF-add27 s (neg27 s) ⟩
    st27-toGF s +gf27 st27-toGF (neg27 s)
  ≡⟨ cong-+27 refl (st27-toGF-neg27 s) ⟩
    st27-toGF s +gf27 negate27 (st27-toGF s)
  ≡⟨ +gf27-inverse (st27-toGF s) ⟩
    gf27-zero
  ≡⟨ sym st27-toGF-origin27 ⟩
    st27-toGF origin27
  ∎)

add27-inverseˡ : ∀ s → add27 (neg27 s) s ≡ origin27
add27-inverseˡ s = trans (add27-comm (neg27 s) s) (add27-inverseʳ s)

neg27-origin27 : neg27 origin27 ≡ origin27
neg27-origin27 = st27-toGF-inj (neg27 origin27) origin27 (
  begin
    st27-toGF (neg27 origin27)
  ≡⟨ st27-toGF-neg27 origin27 ⟩
    negate27 (st27-toGF origin27)
  ≡⟨ cong negate27 st27-toGF-origin27 ⟩
    negate27 gf27-zero
  ≡⟨ refl ⟩
    gf27-zero
  ≡⟨ sym st27-toGF-origin27 ⟩
    st27-toGF origin27
  ∎)

--------------------------------------------------------------------------------
-- 2. 平移不改变差
--------------------------------------------------------------------------------

-- GF27 侧：(x + z) − (y + z) ≡ x − y。
gf27-sub-shift : ∀ x y z →
  (x +gf27 z) +gf27 negate27 (y +gf27 z) ≡ x +gf27 negate27 y
gf27-sub-shift x y z =
  begin
    (x +gf27 z) +gf27 negate27 (y +gf27 z)
  ≡⟨ cong (λ w → (x +gf27 z) +gf27 w) (negate27-add y z) ⟩
    (x +gf27 z) +gf27 (negate27 y +gf27 negate27 z)
  ≡⟨ cong (λ w → (x +gf27 z) +gf27 w) (+gf27-comm (negate27 y) (negate27 z)) ⟩
    (x +gf27 z) +gf27 (negate27 z +gf27 negate27 y)
  ≡⟨ sym (+gf27-assoc (x +gf27 z) (negate27 z) (negate27 y)) ⟩
    ((x +gf27 z) +gf27 negate27 z) +gf27 negate27 y
  ≡⟨ cong (λ w → w +gf27 negate27 y) (gf27-cancel x z) ⟩
    x +gf27 negate27 y
  ∎

-- ★ (t + u) − (s + u) ≡ t − s（这里「−」写成 add27 _ (neg27 _)）。
sub27-shift : ∀ t s u →
  add27 (add27 t u) (neg27 (add27 s u)) ≡ add27 t (neg27 s)
sub27-shift t s u =
  st27-toGF-inj (add27 (add27 t u) (neg27 (add27 s u))) (add27 t (neg27 s)) (
    begin
      st27-toGF (add27 (add27 t u) (neg27 (add27 s u)))
    ≡⟨ st27-toGF-add27 (add27 t u) (neg27 (add27 s u)) ⟩
      st27-toGF (add27 t u) +gf27 st27-toGF (neg27 (add27 s u))
    ≡⟨ cong-+27 (st27-toGF-add27 t u)
                (trans (st27-toGF-neg27 (add27 s u))
                       (cong negate27 (st27-toGF-add27 s u))) ⟩
      (st27-toGF t +gf27 st27-toGF u) +gf27 negate27 (st27-toGF s +gf27 st27-toGF u)
    ≡⟨ gf27-sub-shift (st27-toGF t) (st27-toGF s) (st27-toGF u) ⟩
      st27-toGF t +gf27 negate27 (st27-toGF s)
    ≡⟨ cong-+27 refl (sym (st27-toGF-neg27 s)) ⟩
      st27-toGF t +gf27 st27-toGF (neg27 s)
    ≡⟨ sym (st27-toGF-add27 t (neg27 s)) ⟩
      st27-toGF (add27 t (neg27 s))
    ∎)

--------------------------------------------------------------------------------
-- 3. 平移不变关系与差集
--------------------------------------------------------------------------------

-- 平移不变：同时平移两端的坐标，关系不变。
TransInv27 : Rel27 → Set
TransInv27 R =
  ∀ s t u → rel27-lookup R (add27 s u) (add27 t u) ≡ rel27-lookup R s t

-- 差集 → 关系：R_D (s, t) = D (t − s)。
diffRel27 : (State27 → Bool) → Rel27
diffRel27 D = rel27-from-pred (λ s t → D (add27 t (neg27 s)))

-- 关系 → 差集：原点那一行。
relDiff27 : Rel27 → State27 → Bool
relDiff27 R d = rel27-lookup R origin27 d

diffRel27-lookup : ∀ D s t →
  rel27-lookup (diffRel27 D) s t ≡ D (add27 t (neg27 s))
diffRel27-lookup D s t = rel27-from-pred-lookup (λ a b → D (add27 b (neg27 a))) s t

-- ★ 差集关系平移不变。
diffRel27-invariant : ∀ D → TransInv27 (diffRel27 D)
diffRel27-invariant D s t u =
  trans (diffRel27-lookup D (add27 s u) (add27 t u))
        (trans (cong D (sub27-shift t s u))
               (sym (diffRel27-lookup D s t)))

-- 平移不变 ⇒ 每一格等于原点行上「差相同」的那一格：R (s, t) = R (0, t − s)。
trans-inv-row : (R : Rel27) → TransInv27 R → ∀ s t →
  rel27-lookup R s t ≡ rel27-lookup R origin27 (add27 t (neg27 s))
trans-inv-row R p s t =
  trans (sym (p s t (neg27 s)))
        (cong (λ z → rel27-lookup R z (add27 t (neg27 s))) (add27-inverseʳ s))

-- ★ 平移不变的 R 等于由它自己的差集造出的关系（表层面的相等）。
trans-inv-classify : (R : Rel27) → TransInv27 R → diffRel27 (relDiff27 R) ≡ R
trans-inv-classify R p =
  rel27-ext (diffRel27 (relDiff27 R)) R pointwise
  where
  pointwise : ∀ s t →
    rel27-lookup (diffRel27 (relDiff27 R)) s t ≡ rel27-lookup R s t
  pointwise s t =
    trans (diffRel27-lookup (relDiff27 R) s t) (sym (trans-inv-row R p s t))

-- ★ 另一个方向的往返：差集 → 关系 → 差集，逐点回到自己。
relDiff27-diffRel27 : ∀ D d → relDiff27 (diffRel27 D) d ≡ D d
relDiff27-diffRel27 D d =
  trans (diffRel27-lookup D origin27 d) (cong D sub27-origin)
  where
  sub27-origin : add27 d (neg27 origin27) ≡ d
  sub27-origin = trans (cong (λ z → add27 d z) neg27-origin27) (add27-identityʳ d)

--------------------------------------------------------------------------------
-- 4. 计数：State27 → Bool ≅ Fin (2 ^ 27)
--------------------------------------------------------------------------------

stateFunToFin : (State27 → Bool) → Fin (2 ^ 27)
-- 隐参数显式给出，否则合一器要从 2 ^ 27 反解，解不开（同 Rel27Count 的做法）。
-- 注意两个函数的角色相反：funToFin {m = 定义域大小} {n = 值域大小}，
-- finToFun {m = 值域大小} {n = 定义域大小}（stdlib Data/Fin/Base 的定义）。
stateFunToFin D = funToFin {m = 27} {n = 2} (λ k → boolToFin (D (st27-decode k)))

finToStateFun : Fin (2 ^ 27) → State27 → Bool
finToStateFun k s = finToBool (finToFun {m = 2} {n = 27} k (st27-code s))

-- ★ 往返（逐点）。
fin-stateFun-round : ∀ D s → finToStateFun (stateFunToFin D) s ≡ D s
fin-stateFun-round D s =
  trans (cong finToBool (finToFun-funToFin (λ k → boolToFin (D (st27-decode k)))
                                          (st27-code s)))
        (trans (cong (λ z → finToBool (boolToFin (D z))) (st27-decode-code s))
               (bool-fin-round (D s)))

-- ★ 往返。
stateFun-fin-round : ∀ k → stateFunToFin (finToStateFun k) ≡ k
stateFun-fin-round k =
  trans (funToFin-cong {m = 27} {n = 2} pointwise) (funToFin-finToFin {m = 27} {n = 2} k)
  where
  pointwise : ∀ i →
    boolToFin (finToBool (finToFun k (st27-code (st27-decode i)))) ≡ finToFun k i
  pointwise i =
    trans (cong (λ z → boolToFin (finToBool z))
                 (cong (finToFun k) (st27-code-decode i)))
          (fin-bool-round (finToFun k i))
