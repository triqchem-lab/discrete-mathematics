{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.FrobInv27
-- 既平移不变又 Frobenius 不变的 27×27 关系 ≅ (Orbit11 → Bool)，共 2^11 个。
--
-- 数学背景
--   平移不变的关系就是差集关系 R_D(s,t) = D(t − s)（Logic.TransInv27）。
--   再要求 frob27 同时作用在两端时不变（Frobenius 不变）：frob27 对加法是线性的，
--   所以这等价于差集 D 本身 frob 不变：D(frob d) = D(d)。
--   frob27 在 State27 上的轨道共 11 条（Logic.Orbit11），frob 不变的 D 在每条轨道上
--   取常值，于是由 11 个轨道上的值（Orbit11 → Bool）决定。
--
-- 本件
--   1. frob27 的线性：frob27-add / frob27-neg / frob27-sub（从 GF27 的 frobenius-add、
--      Linear27 frobenius、negF-is-scalar 搬运；frob27-toGF 是 Transition27 的现成引理）。
--   2. ★ frobInv-diff→ / ★ frobInv-diff←：对差集关系 R_D，
--      「R_D 的 Frobenius 不变」⟺「D frob 不变」。
--   3. ★ orbit-constant：frob 不变的 D 在每条轨道上取常值（用 Orbit11.members-generated）；
--      ★ orbit-const：于是 D 在任何状态上的值等于它在所在轨道代表元上的值。
--   4. ★ 两个方向的往返（Orbit11 → Bool ↔ frob 不变的差集）。
--   5. ★ relDiff27-frob-inv（既平移不变又 Frobenius 不变的 R，它的原点那一行 frob 不变）与
--      ★ trans-frob-inv-classify（表层面）：这样的 R 等于由「原点那一行在 11 个轨道上的值」
--      造出的差集关系。
--   6. 计数：Orbit11 → Bool ≅ Fin (2 ^ 11)。
--
-- 诚实边界
--   · 没有把 4–5 打包成等价记录；它们是逐条性质。
--   · 第 2 条只对差集关系陈述。任意关系的 Frobenius 不变本身不蕴含差集表示，
--     要与平移不变合用（第 5 条）。
--
-- 复用（先查后写）：GF27 的 frobenius-add / Linear27 / LF27 / negF-is-scalar / cong-+27
--   与等式推理组合子；Transition27 的 frob27-toGF；TransInv27 的 add27 / neg27 /
--   diffRel27 / relDiff27 / trans-inv-classify / trans-inv-row；Orbit11 的分类；
--   Rel27Algebra 的 rel27-ext；Rel27Count 与 stdlib 的 funToFin / finToFun。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.FrobInv27 where

open import Data.Nat using (_^_)
open import Data.Bool using (Bool; true)
open import Data.Fin using (Fin)
open import Data.Fin.Base using (funToFin; finToFun)
open import Data.Fin.Properties using (funToFin-finToFin; finToFun-funToFin)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym; subst)

open import Sovereign.Base.Trit using (T₂)
open import Sovereign.Algebra.FieldTower.GF27
  using (_+gf27_; negate27; frobenius; frobenius-add; _*s27_; negF-is-scalar;
         Linear27; LF27; cong-+27; begin_; _≡⟨_⟩_; _∎)
open import Sovereign.Logic.State27 using (State27; st27-toGF)
open import Sovereign.Logic.Transition27 using (frob27; frob27-toGF)
open import Sovereign.Logic.Relation27 using (Rel27; rel27-lookup)
open import Sovereign.Logic.Rel27Algebra using (rel27-ext)
open import Sovereign.Logic.Rel27Count
  using (boolToFin; finToBool; fin-bool-round; bool-fin-round; funToFin-cong)
open import Sovereign.Logic.Orbit11
  using (Orbit11; inMembers; classify27; orbit-rep;
         classify27-correct; classify27-rep; members-generated)
open import Sovereign.Logic.TransInv27
  using (origin27; add27; neg27; st27-toGF-inj; st27-toGF-add27; st27-toGF-neg27;
         neg27-origin27; add27-identityʳ;
         diffRel27; relDiff27; diffRel27-lookup;
         TransInv27; trans-inv-classify; trans-inv-row)

--------------------------------------------------------------------------------
-- 1. frob27 的线性
--------------------------------------------------------------------------------

frob27-origin27 : frob27 origin27 ≡ origin27
frob27-origin27 = refl

frob27-add : ∀ s t → frob27 (add27 s t) ≡ add27 (frob27 s) (frob27 t)
frob27-add s t = st27-toGF-inj (frob27 (add27 s t)) (add27 (frob27 s) (frob27 t)) (
  begin
    st27-toGF (frob27 (add27 s t))
  ≡⟨ frob27-toGF (add27 s t) ⟩
    frobenius (st27-toGF (add27 s t))
  ≡⟨ cong frobenius (st27-toGF-add27 s t) ⟩
    frobenius (st27-toGF s +gf27 st27-toGF t)
  ≡⟨ frobenius-add (st27-toGF s) (st27-toGF t) ⟩
    frobenius (st27-toGF s) +gf27 frobenius (st27-toGF t)
  ≡⟨ cong-+27 (sym (frob27-toGF s)) (sym (frob27-toGF t)) ⟩
    st27-toGF (frob27 s) +gf27 st27-toGF (frob27 t)
  ≡⟨ sym (st27-toGF-add27 (frob27 s) (frob27 t)) ⟩
    st27-toGF (add27 (frob27 s) (frob27 t))
  ∎)

-- GF27 侧一条（按名字检索库里没有）：frobenius 与取负可交换。
-- 用现成的 negate27 x ≡ T₂ *s27 x 与 LF27 的数乘性。
frobenius-negate27 : ∀ x → frobenius (negate27 x) ≡ negate27 (frobenius x)
frobenius-negate27 x =
  begin
    frobenius (negate27 x)
  ≡⟨ cong frobenius (negF-is-scalar x) ⟩
    frobenius (T₂ *s27 x)
  ≡⟨ Linear27.lscalar LF27 T₂ x ⟩
    T₂ *s27 frobenius x
  ≡⟨ sym (negF-is-scalar (frobenius x)) ⟩
    negate27 (frobenius x)
  ∎

frob27-neg : ∀ s → frob27 (neg27 s) ≡ neg27 (frob27 s)
frob27-neg s = st27-toGF-inj (frob27 (neg27 s)) (neg27 (frob27 s)) (
  begin
    st27-toGF (frob27 (neg27 s))
  ≡⟨ frob27-toGF (neg27 s) ⟩
    frobenius (st27-toGF (neg27 s))
  ≡⟨ cong frobenius (st27-toGF-neg27 s) ⟩
    frobenius (negate27 (st27-toGF s))
  ≡⟨ frobenius-negate27 (st27-toGF s) ⟩
    negate27 (frobenius (st27-toGF s))
  ≡⟨ cong negate27 (sym (frob27-toGF s)) ⟩
    negate27 (st27-toGF (frob27 s))
  ≡⟨ sym (st27-toGF-neg27 (frob27 s)) ⟩
    st27-toGF (neg27 (frob27 s))
  ∎)

-- frob27 保持差：frob (t − s) ≡ frob t − frob s。
frob27-sub : ∀ t s → frob27 (add27 t (neg27 s)) ≡ add27 (frob27 t) (neg27 (frob27 s))
frob27-sub t s =
  trans (frob27-add t (neg27 s))
        (cong (λ z → add27 (frob27 t) z) (frob27-neg s))

--------------------------------------------------------------------------------
-- 2. 差集关系的 Frobenius 不变 ⟺ 差集 frob 不变
--------------------------------------------------------------------------------

-- Frobenius 不变：两端同时取 frob27，关系不变。
FrobInv27 : Rel27 → Set
FrobInv27 R = ∀ s t → rel27-lookup R (frob27 s) (frob27 t) ≡ rel27-lookup R s t

-- ★ 差集 frob 不变 ⇒ R_D 的 Frobenius 不变。
frobInv-diff→ : (D : State27 → Bool) → (∀ d → D (frob27 d) ≡ D d) →
                FrobInv27 (diffRel27 D)
frobInv-diff→ D h s t =
  trans (diffRel27-lookup D (frob27 s) (frob27 t))
        (trans (cong D (sym (frob27-sub t s)))
               (trans (h (add27 t (neg27 s)))
                      (sym (diffRel27-lookup D s t))))

-- d − 0 ≡ d（TransInv27 里是局部引理，这里顶层再写一次）。
sub-origin : ∀ d → add27 d (neg27 origin27) ≡ d
sub-origin d = trans (cong (λ z → add27 d z) neg27-origin27) (add27-identityʳ d)

-- ★ R_D 的 Frobenius 不变 ⇒ 差集 frob 不变。
frobInv-diff← : (D : State27 → Bool) → FrobInv27 (diffRel27 D) →
                ∀ d → D (frob27 d) ≡ D d
frobInv-diff← D p d =
  begin
    D (frob27 d)
  ≡⟨ cong D (sym (sub-origin (frob27 d))) ⟩
    D (add27 (frob27 d) (neg27 origin27))
  ≡⟨ sym (diffRel27-lookup D origin27 (frob27 d)) ⟩
    rel27-lookup (diffRel27 D) origin27 (frob27 d)
  ≡⟨ cong (λ z → rel27-lookup (diffRel27 D) z (frob27 d)) (sym frob27-origin27) ⟩
    rel27-lookup (diffRel27 D) (frob27 origin27) (frob27 d)
  ≡⟨ p origin27 d ⟩
    rel27-lookup (diffRel27 D) origin27 d
  ≡⟨ diffRel27-lookup D origin27 d ⟩
    D (add27 d (neg27 origin27))
  ≡⟨ cong D (sub-origin d) ⟩
    D d
  ∎

--------------------------------------------------------------------------------
-- 3. frob 不变的差集在每条轨道上取常值
--------------------------------------------------------------------------------

-- ★ 在轨道 o 内，D 的值等于它在代表元上的值。
orbit-constant : (D : State27 → Bool) → (∀ d → D (frob27 d) ≡ D d) →
                 ∀ o s → inMembers s o ≡ true → D s ≡ D (orbit-rep o)
orbit-constant D h o s m = iter (members-generated o s m)
  where
  iter : (s ≡ orbit-rep o) ⊎ (s ≡ frob27 (orbit-rep o)) ⊎
         (s ≡ frob27 (frob27 (orbit-rep o))) →
         D s ≡ D (orbit-rep o)
  iter (inj₁ e) = cong D e
  iter (inj₂ (inj₁ e)) =
    trans (cong D e) (h (orbit-rep o))
  iter (inj₂ (inj₂ e)) =
    trans (cong D e) (trans (h (frob27 (orbit-rep o))) (h (orbit-rep o)))

-- ★ 于是 frob 不变的 D 在任何状态上的值，等于它在所在轨道代表元上的值。
orbit-const : (D : State27 → Bool) → (∀ d → D (frob27 d) ≡ D d) →
              ∀ s → D s ≡ D (orbit-rep (classify27 s))
orbit-const D h s = orbit-constant D h (classify27 s) s (classify27-correct s)

--------------------------------------------------------------------------------
-- 4. Orbit11 → Bool ↔ frob 不变的差集
--------------------------------------------------------------------------------

-- 轨道上的值 → 差集：每个状态取它所在轨道的值。
orbitFun→diff : (Orbit11 → Bool) → State27 → Bool
orbitFun→diff B s = B (classify27 s)

-- 差集 → 轨道上的值：在代表元上取值。
diff→orbitFun : (State27 → Bool) → Orbit11 → Bool
diff→orbitFun D o = D (orbit-rep o)

-- ★ 往返 1：Orbit11 → Bool → 差集 → Orbit11 → Bool。
orbitFun-round : ∀ B o → diff→orbitFun (orbitFun→diff B) o ≡ B o
orbitFun-round B o = cong B (classify27-rep o)

-- ★ 往返 2：frob 不变的差集 → Orbit11 → Bool → 差集，逐点回到自己。
diff-round : (D : State27 → Bool) → (∀ d → D (frob27 d) ≡ D d) →
             ∀ s → orbitFun→diff (diff→orbitFun D) s ≡ D s
diff-round D h s = sym (orbit-const D h s)

--------------------------------------------------------------------------------
-- 5. 分类（表层面）
--------------------------------------------------------------------------------

-- ★ 既平移不变又 Frobenius 不变的 R，它的原点那一行 frob 不变
--   （R 的 Frobenius 不变经 trans-inv-classify 搬到差集关系上，再用 frobInv-diff←）。
relDiff27-frob-inv : (R : Rel27) → TransInv27 R → FrobInv27 R →
                     ∀ d → relDiff27 R (frob27 d) ≡ relDiff27 R d
relDiff27-frob-inv R pt pf =
  frobInv-diff← (relDiff27 R) (subst FrobInv27 (sym (trans-inv-classify R pt)) pf)

-- ★ 既平移不变又 Frobenius 不变的 R，等于由「原点那一行在 11 个轨道上的值」
--   造出的差集关系。
trans-frob-inv-classify : (R : Rel27) → TransInv27 R → FrobInv27 R →
  diffRel27 (orbitFun→diff (diff→orbitFun (relDiff27 R))) ≡ R
trans-frob-inv-classify R pt pf =
  rel27-ext (diffRel27 (orbitFun→diff (diff→orbitFun (relDiff27 R)))) R pointwise
  where
  -- D′：原点那一行在每个轨道上的值。
  D′ : State27 → Bool
  D′ = orbitFun→diff (diff→orbitFun (relDiff27 R))
  -- R 的 Frobenius 不变经 trans-inv-classify 搬到差集关系上 ⇒ 原点那一行 frob 不变。
  hd : ∀ d → relDiff27 R (frob27 d) ≡ relDiff27 R d
  hd = relDiff27-frob-inv R pt pf
  pointwise : ∀ s t → rel27-lookup (diffRel27 D′) s t ≡ rel27-lookup R s t
  pointwise s t =
    trans (diffRel27-lookup D′ s t)
          (trans (diff-round (relDiff27 R) hd (add27 t (neg27 s)))
                 (sym (trans-inv-row R pt s t)))

--------------------------------------------------------------------------------
-- 6. 计数：Orbit11 → Bool ≅ Fin (2 ^ 11)
--------------------------------------------------------------------------------

-- 隐参数显式给出（funToFin 的 m 是定义域大小、n 是值域大小；finToFin 类引理同 funToFin，
-- finToFun 相反），否则合一器要从 2 ^ 11 反解。
orbitFunToFin : (Orbit11 → Bool) → Fin (2 ^ 11)
orbitFunToFin B = funToFin {m = 11} {n = 2} (λ o → boolToFin (B o))

finToOrbitFun : Fin (2 ^ 11) → Orbit11 → Bool
finToOrbitFun k o = finToBool (finToFun {m = 2} {n = 11} k o)

-- ★ 往返（逐点）。
fin-orbitFun-round : ∀ B o → finToOrbitFun (orbitFunToFin B) o ≡ B o
fin-orbitFun-round B o =
  trans (cong finToBool (finToFun-funToFin (λ o′ → boolToFin (B o′)) o))
        (bool-fin-round (B o))

-- ★ 往返。
orbitFun-fin-round : ∀ k → orbitFunToFin (finToOrbitFun k) ≡ k
orbitFun-fin-round k =
  trans (funToFin-cong {m = 11} {n = 2} pointwise)
        (funToFin-finToFin {m = 11} {n = 2} k)
  where
  pointwise : ∀ o →
    boolToFin (finToBool (finToFun {m = 2} {n = 11} k o)) ≡
    finToFun {m = 2} {n = 11} k o
  pointwise o = fin-bool-round (finToFun {m = 2} {n = 11} k o)
