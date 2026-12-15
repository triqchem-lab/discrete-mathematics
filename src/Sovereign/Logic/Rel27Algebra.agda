{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Rel27Algebra
-- Rel27 上的关系代数律（构造性片段；全部是**表层面**的等式）。
--
-- 数学背景
--   Relation27 的运算（并 / 交 / 补 / 零 / 满 / 复合 / 恒等）都定义在 27×27 的 Bool 表上。
--   本件给两张表的外延性，并把 Bool 律与关系代数律提升到表层面：
--     · ★ rel27-ext : 逐点 lookup 相等 ⇒ 两张表相等（依赖 Relation27.rel27-from-to）；
--     · 布尔代数律：并 / 交的交换律、结合律、吸收律、分配律；零 / 满的单位元与零元；
--       补的互补律、对合律、De Morgan；
--     · 复合：★ rel27-compose-assoc（结合律）、对并的左 / 右分配律、零关系是复合的零元、
--       恒等关系是单位元（Relation27 已有成立层面的版本，这里升到表层面）；
--     · 逆关系：对合、保并 / 保交、反序保复合（rel27-converse-compose）、恒等关系的逆是自身。
--   「构造性片段」的意思：没有碰需要排中律的那几条（例如 ¬(R∘S) 的刻画）。
--
-- 为什么都能做成表层面
--   并 / 交 / 补的 lookup 就是逐点的 ∨ / ∧ / not（rel27-*-lookup），复合的 lookup 是
--   isYes (compose-step …)。所以每条律都先用 rel27-law 化成逐点 Bool 等式：
--   Bool 部分用 stdlib 的 Data.Bool.Properties（实参显式给出；De Morgan 那里没有现成形式，
--   逐案 refl）；复合部分用 Relation27 已有的成立层面刻画（rel27-compose-holds→ / ← 等）
--   经 bool-iff-eq 转成等式，不对 compose-step 的值做 with 分裂。
--
-- 复用（先查后写）：Relation27（运算与成立层面刻画、rel27-from-to、rel27-from-pred-lookup、
--   compose-step、isYes-holds、rel27-zero-not）、Data.Bool.Properties（吸收律 ∨-abs-∧ / ∧-abs-∨
--   直接用；bool-iff-eq 没能用它的 ⇔→≡，原因见该定义处）、Data.Vec.Properties.tabulate-cong。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Rel27Algebra where

open import Data.Bool using (Bool; true; false; not; _∨_; _∧_)
open import Data.Bool.Properties
  using (∨-comm; ∨-assoc; ∧-comm; ∧-assoc; ∨-identityˡ; ∨-identityʳ; ∧-identityˡ; ∧-identityʳ;
         ∨-zeroˡ; ∨-zeroʳ; ∧-zeroˡ; ∧-zeroʳ; ∧-distribˡ-∨; ∧-distribʳ-∨; ∨-distribˡ-∧;
         ∨-distribʳ-∧; ∨-inverseʳ; ∧-inverseʳ; not-involutive; ∨-abs-∧; ∧-abs-∨)
open import Data.Product using (_×_; _,_; ∃)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Vec.Properties using (tabulate-cong)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Relation.Nullary.Decidable.Core using (isYes)

open import Sovereign.Logic.State27 using (State27; st27-decode)
open import Sovereign.Logic.Relation27
  using (Rel27; rel27-lookup; Rel27-holds; rel27-from-pred; rel27-from-pred-lookup;
         rel27-from-to; rel27-union; rel27-intersect; rel27-complement; rel27-zero;
         rel27-full; rel27-compose; rel27-compose-holds→; rel27-compose-holds←;
         compose-step; rel27-id; rel27-id-holds→; rel27-id-holds←;
         rel27-compose-idˡ→; rel27-compose-idˡ←; rel27-compose-idʳ→; rel27-compose-idʳ←;
         rel27-zero-not; rel27-false≢true; isYes-holds)

--------------------------------------------------------------------------------
-- 1. 外延性与各运算的 lookup
--------------------------------------------------------------------------------

-- 逐点相等的 Bool 谓词给出相同的表。
rel27-from-pred-cong : ∀ f g → (∀ s t → f s t ≡ g s t) →
                       rel27-from-pred f ≡ rel27-from-pred g
rel27-from-pred-cong f g h =
  tabulate-cong (λ i → tabulate-cong (λ j → h (st27-decode i) (st27-decode j)))

-- ★ 逐点 lookup 相等 ⇒ 两张表相等。
rel27-ext : ∀ R S → (∀ s t → rel27-lookup R s t ≡ rel27-lookup S s t) → R ≡ S
rel27-ext R S h =
  trans (sym (rel27-from-to R))
        (trans (rel27-from-pred-cong (λ a b → rel27-lookup R a b)
                                     (λ a b → rel27-lookup S a b) h)
               (rel27-from-to S))

-- 用法：先把两边的 lookup 化成 Bool 表达式 f、g，再证 f ≡ g。
rel27-law :
  ∀ (R S : Rel27) {f g : State27 → State27 → Bool} →
  (∀ s t → rel27-lookup R s t ≡ f s t) →
  (∀ s t → rel27-lookup S s t ≡ g s t) →
  (∀ s t → f s t ≡ g s t) → R ≡ S
rel27-law R S lf lg h =
  rel27-ext R S (λ s t → trans (lf s t) (trans (h s t) (sym (lg s t))))

rel27-union-lookup : ∀ R S s t →
  rel27-lookup (rel27-union R S) s t ≡ rel27-lookup R s t ∨ rel27-lookup S s t
rel27-union-lookup R S s t =
  rel27-from-pred-lookup (λ a b → rel27-lookup R a b ∨ rel27-lookup S a b) s t

rel27-intersect-lookup : ∀ R S s t →
  rel27-lookup (rel27-intersect R S) s t ≡ rel27-lookup R s t ∧ rel27-lookup S s t
rel27-intersect-lookup R S s t =
  rel27-from-pred-lookup (λ a b → rel27-lookup R a b ∧ rel27-lookup S a b) s t

rel27-complement-lookup : ∀ R s t →
  rel27-lookup (rel27-complement R) s t ≡ not (rel27-lookup R s t)
rel27-complement-lookup R s t =
  rel27-from-pred-lookup (λ a b → not (rel27-lookup R a b)) s t

rel27-zero-lookup : ∀ s t → rel27-lookup rel27-zero s t ≡ false
rel27-zero-lookup s t = rel27-from-pred-lookup (λ _ _ → false) s t

rel27-full-lookup : ∀ s t → rel27-lookup rel27-full s t ≡ true
rel27-full-lookup s t = rel27-from-pred-lookup (λ _ _ → true) s t

rel27-compose-lookup : ∀ R S s t →
  rel27-lookup (rel27-compose R S) s t ≡ isYes (compose-step R S s t)
rel27-compose-lookup R S s t =
  rel27-from-pred-lookup (λ a b → isYes (compose-step R S a b)) s t

--------------------------------------------------------------------------------
-- 2. Bool 小引理
--------------------------------------------------------------------------------

-- Data.Bool.Properties（2.4.1）里没有现成形式的几条：∨-cong / ∧-cong / not-cong、
-- ∨-holds→ / ← 与下面两条 De Morgan（De Morgan 的一般版本在
-- Algebra.Lattice.Properties.BooleanAlgebra，要对布尔代数包实例化；这里 4 个取值逐案 refl 更短）。
∨-cong : ∀ {a a′ b b′ : Bool} → a ≡ a′ → b ≡ b′ → (a ∨ b) ≡ (a′ ∨ b′)
∨-cong refl refl = refl

∧-cong : ∀ {a a′ b b′ : Bool} → a ≡ a′ → b ≡ b′ → (a ∧ b) ≡ (a′ ∧ b′)
∧-cong refl refl = refl

not-cong : ∀ {a b : Bool} → a ≡ b → not a ≡ not b
not-cong refl = refl

-- 逐点等价 ⇒ Bool 相等。stdlib 的 ⇔→≡（Data.Bool.Properties）是同一件事，但要包成
-- Equivalence 记录来用，本机留下未解元变量（2026-12-15 探针实测，显式给隐参数也一样）；
-- 这里 4 个取值逐案证。
bool-iff-eq : ∀ a b → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
bool-iff-eq true  true  _  _  = refl
bool-iff-eq true  false f  _  = ⊥-elim (rel27-false≢true (f refl))
bool-iff-eq false true  _  g  = ⊥-elim (rel27-false≢true (g refl))
bool-iff-eq false false _  _  = refl

bool-de-morgan-∨ : ∀ a b → not (a ∨ b) ≡ not a ∧ not b
bool-de-morgan-∨ true  true  = refl
bool-de-morgan-∨ true  false = refl
bool-de-morgan-∨ false true  = refl
bool-de-morgan-∨ false false = refl

bool-de-morgan-∧ : ∀ a b → not (a ∧ b) ≡ not a ∨ not b
bool-de-morgan-∧ true  true  = refl
bool-de-morgan-∧ true  false = refl
bool-de-morgan-∧ false true  = refl
bool-de-morgan-∧ false false = refl

∨-holds→ : ∀ a b → (a ∨ b) ≡ true → a ≡ true ⊎ b ≡ true
∨-holds→ true  b     _  = inj₁ refl
∨-holds→ false true  _  = inj₂ refl
∨-holds→ false false ()

∨-holds← : ∀ a b → (a ≡ true ⊎ b ≡ true) → (a ∨ b) ≡ true
∨-holds← true  b     _         = refl
∨-holds← false true  _         = refl
∨-holds← false false (inj₁ ())

--------------------------------------------------------------------------------
-- 3. 布尔代数律（表层面）
--------------------------------------------------------------------------------

-- 说明：stdlib 的 Bool 律这里都给显式实参，「lookup (tabulate …) …」对抽象下标不归约，
-- (?a ∨ ?b) ≡ (lookup … ∨ lookup …) 这类约束合一器解不开；实参写全之后就只是转换检查。
-- rel27-law 的两张表也显式写出。
rel27-union-comm : ∀ R S → rel27-union R S ≡ rel27-union S R
rel27-union-comm R S =
  rel27-law (rel27-union R S) (rel27-union S R)
    (rel27-union-lookup R S) (rel27-union-lookup S R)
    (λ s t → ∨-comm (rel27-lookup R s t) (rel27-lookup S s t))

rel27-union-assoc : ∀ R S T →
  rel27-union (rel27-union R S) T ≡ rel27-union R (rel27-union S T)
rel27-union-assoc R S T =
  rel27-law (rel27-union (rel27-union R S) T) (rel27-union R (rel27-union S T))
    (λ s t → trans (rel27-union-lookup (rel27-union R S) T s t)
                   (∨-cong (rel27-union-lookup R S s t) refl))
    (λ s t → trans (rel27-union-lookup R (rel27-union S T) s t)
                   (∨-cong refl (rel27-union-lookup S T s t)))
    (λ s t → ∨-assoc (rel27-lookup R s t) (rel27-lookup S s t) (rel27-lookup T s t))

rel27-intersect-comm : ∀ R S → rel27-intersect R S ≡ rel27-intersect S R
rel27-intersect-comm R S =
  rel27-law (rel27-intersect R S) (rel27-intersect S R)
    (rel27-intersect-lookup R S) (rel27-intersect-lookup S R)
    (λ s t → ∧-comm (rel27-lookup R s t) (rel27-lookup S s t))

rel27-intersect-assoc : ∀ R S T →
  rel27-intersect (rel27-intersect R S) T ≡ rel27-intersect R (rel27-intersect S T)
rel27-intersect-assoc R S T =
  rel27-law (rel27-intersect (rel27-intersect R S) T) (rel27-intersect R (rel27-intersect S T))
    (λ s t → trans (rel27-intersect-lookup (rel27-intersect R S) T s t)
                   (∧-cong (rel27-intersect-lookup R S s t) refl))
    (λ s t → trans (rel27-intersect-lookup R (rel27-intersect S T) s t)
                   (∧-cong refl (rel27-intersect-lookup S T s t)))
    (λ s t → ∧-assoc (rel27-lookup R s t) (rel27-lookup S s t) (rel27-lookup T s t))

-- 吸收律
rel27-union-absorb : ∀ R S → rel27-union R (rel27-intersect R S) ≡ R
rel27-union-absorb R S =
  rel27-law (rel27-union R (rel27-intersect R S)) R
    (λ s t → trans (rel27-union-lookup R (rel27-intersect R S) s t)
                   (∨-cong refl (rel27-intersect-lookup R S s t)))
    (λ s t → refl {x = rel27-lookup R s t})
    (λ s t → ∨-abs-∧ (rel27-lookup R s t) (rel27-lookup S s t))

rel27-intersect-absorb : ∀ R S → rel27-intersect R (rel27-union R S) ≡ R
rel27-intersect-absorb R S =
  rel27-law (rel27-intersect R (rel27-union R S)) R
    (λ s t → trans (rel27-intersect-lookup R (rel27-union R S) s t)
                   (∧-cong refl (rel27-union-lookup R S s t)))
    (λ s t → refl {x = rel27-lookup R s t})
    (λ s t → ∧-abs-∨ (rel27-lookup R s t) (rel27-lookup S s t))

-- 分配律（ˡ / ʳ 按 stdlib：ˡ = 不变的那个因子在左）
rel27-intersect-distribˡ : ∀ R S T →
  rel27-intersect R (rel27-union S T) ≡
  rel27-union (rel27-intersect R S) (rel27-intersect R T)
rel27-intersect-distribˡ R S T =
  rel27-law (rel27-intersect R (rel27-union S T))
            (rel27-union (rel27-intersect R S) (rel27-intersect R T))
    (λ s t → trans (rel27-intersect-lookup R (rel27-union S T) s t)
                   (∧-cong refl (rel27-union-lookup S T s t)))
    (λ s t → trans (rel27-union-lookup (rel27-intersect R S) (rel27-intersect R T) s t)
                   (∨-cong (rel27-intersect-lookup R S s t) (rel27-intersect-lookup R T s t)))
    (λ s t → ∧-distribˡ-∨ (rel27-lookup R s t) (rel27-lookup S s t) (rel27-lookup T s t))

rel27-intersect-distribʳ : ∀ R S T →
  rel27-intersect (rel27-union R S) T ≡
  rel27-union (rel27-intersect R T) (rel27-intersect S T)
rel27-intersect-distribʳ R S T =
  rel27-law (rel27-intersect (rel27-union R S) T)
            (rel27-union (rel27-intersect R T) (rel27-intersect S T))
    (λ s t → trans (rel27-intersect-lookup (rel27-union R S) T s t)
                   (∧-cong (rel27-union-lookup R S s t) refl))
    (λ s t → trans (rel27-union-lookup (rel27-intersect R T) (rel27-intersect S T) s t)
                   (∨-cong (rel27-intersect-lookup R T s t) (rel27-intersect-lookup S T s t)))
    (λ s t → ∧-distribʳ-∨ (rel27-lookup T s t) (rel27-lookup R s t) (rel27-lookup S s t))

rel27-union-distribˡ : ∀ R S T →
  rel27-union R (rel27-intersect S T) ≡
  rel27-intersect (rel27-union R S) (rel27-union R T)
rel27-union-distribˡ R S T =
  rel27-law (rel27-union R (rel27-intersect S T))
            (rel27-intersect (rel27-union R S) (rel27-union R T))
    (λ s t → trans (rel27-union-lookup R (rel27-intersect S T) s t)
                   (∨-cong refl (rel27-intersect-lookup S T s t)))
    (λ s t → trans (rel27-intersect-lookup (rel27-union R S) (rel27-union R T) s t)
                   (∧-cong (rel27-union-lookup R S s t) (rel27-union-lookup R T s t)))
    (λ s t → ∨-distribˡ-∧ (rel27-lookup R s t) (rel27-lookup S s t) (rel27-lookup T s t))

rel27-union-distribʳ : ∀ R S T →
  rel27-union (rel27-intersect R S) T ≡
  rel27-intersect (rel27-union R T) (rel27-union S T)
rel27-union-distribʳ R S T =
  rel27-law (rel27-union (rel27-intersect R S) T)
            (rel27-intersect (rel27-union R T) (rel27-union S T))
    (λ s t → trans (rel27-union-lookup (rel27-intersect R S) T s t)
                   (∨-cong (rel27-intersect-lookup R S s t) refl))
    (λ s t → trans (rel27-intersect-lookup (rel27-union R T) (rel27-union S T) s t)
                   (∧-cong (rel27-union-lookup R T s t) (rel27-union-lookup S T s t)))
    (λ s t → ∨-distribʳ-∧ (rel27-lookup T s t) (rel27-lookup R s t) (rel27-lookup S s t))

-- 单位元与零元
rel27-union-identityˡ : ∀ R → rel27-union rel27-zero R ≡ R
rel27-union-identityˡ R =
  rel27-law (rel27-union rel27-zero R) R
    (λ s t → trans (rel27-union-lookup rel27-zero R s t)
                   (∨-cong (rel27-zero-lookup s t) refl))
    (λ s t → refl {x = rel27-lookup R s t})
    (λ s t → ∨-identityˡ (rel27-lookup R s t))

rel27-union-identityʳ : ∀ R → rel27-union R rel27-zero ≡ R
rel27-union-identityʳ R =
  rel27-law (rel27-union R rel27-zero) R
    (λ s t → trans (rel27-union-lookup R rel27-zero s t)
                   (∨-cong refl (rel27-zero-lookup s t)))
    (λ s t → refl {x = rel27-lookup R s t})
    (λ s t → ∨-identityʳ (rel27-lookup R s t))

rel27-intersect-identityˡ : ∀ R → rel27-intersect rel27-full R ≡ R
rel27-intersect-identityˡ R =
  rel27-law (rel27-intersect rel27-full R) R
    (λ s t → trans (rel27-intersect-lookup rel27-full R s t)
                   (∧-cong (rel27-full-lookup s t) refl))
    (λ s t → refl {x = rel27-lookup R s t})
    (λ s t → ∧-identityˡ (rel27-lookup R s t))

rel27-intersect-identityʳ : ∀ R → rel27-intersect R rel27-full ≡ R
rel27-intersect-identityʳ R =
  rel27-law (rel27-intersect R rel27-full) R
    (λ s t → trans (rel27-intersect-lookup R rel27-full s t)
                   (∧-cong refl (rel27-full-lookup s t)))
    (λ s t → refl {x = rel27-lookup R s t})
    (λ s t → ∧-identityʳ (rel27-lookup R s t))

rel27-union-zeroˡ : ∀ R → rel27-union rel27-full R ≡ rel27-full
rel27-union-zeroˡ R =
  rel27-law (rel27-union rel27-full R) rel27-full
    (λ s t → trans (rel27-union-lookup rel27-full R s t)
                   (∨-cong (rel27-full-lookup s t) refl))
    (λ s t → rel27-full-lookup s t)
    (λ s t → ∨-zeroˡ (rel27-lookup R s t))

rel27-union-zeroʳ : ∀ R → rel27-union R rel27-full ≡ rel27-full
rel27-union-zeroʳ R =
  rel27-law (rel27-union R rel27-full) rel27-full
    (λ s t → trans (rel27-union-lookup R rel27-full s t)
                   (∨-cong refl (rel27-full-lookup s t)))
    (λ s t → rel27-full-lookup s t)
    (λ s t → ∨-zeroʳ (rel27-lookup R s t))

rel27-intersect-zeroˡ : ∀ R → rel27-intersect rel27-zero R ≡ rel27-zero
rel27-intersect-zeroˡ R =
  rel27-law (rel27-intersect rel27-zero R) rel27-zero
    (λ s t → trans (rel27-intersect-lookup rel27-zero R s t)
                   (∧-cong (rel27-zero-lookup s t) refl))
    (λ s t → rel27-zero-lookup s t)
    (λ s t → ∧-zeroˡ (rel27-lookup R s t))

rel27-intersect-zeroʳ : ∀ R → rel27-intersect R rel27-zero ≡ rel27-zero
rel27-intersect-zeroʳ R =
  rel27-law (rel27-intersect R rel27-zero) rel27-zero
    (λ s t → trans (rel27-intersect-lookup R rel27-zero s t)
                   (∧-cong refl (rel27-zero-lookup s t)))
    (λ s t → rel27-zero-lookup s t)
    (λ s t → ∧-zeroʳ (rel27-lookup R s t))

-- 补
rel27-union-complement : ∀ R → rel27-union R (rel27-complement R) ≡ rel27-full
rel27-union-complement R =
  rel27-law (rel27-union R (rel27-complement R)) rel27-full
    (λ s t → trans (rel27-union-lookup R (rel27-complement R) s t)
                   (∨-cong refl (rel27-complement-lookup R s t)))
    (λ s t → rel27-full-lookup s t)
    (λ s t → ∨-inverseʳ (rel27-lookup R s t))

rel27-intersect-complement : ∀ R → rel27-intersect R (rel27-complement R) ≡ rel27-zero
rel27-intersect-complement R =
  rel27-law (rel27-intersect R (rel27-complement R)) rel27-zero
    (λ s t → trans (rel27-intersect-lookup R (rel27-complement R) s t)
                   (∧-cong refl (rel27-complement-lookup R s t)))
    (λ s t → rel27-zero-lookup s t)
    (λ s t → ∧-inverseʳ (rel27-lookup R s t))

rel27-complement-involutive : ∀ R → rel27-complement (rel27-complement R) ≡ R
rel27-complement-involutive R =
  rel27-law (rel27-complement (rel27-complement R)) R
    (λ s t → trans (rel27-complement-lookup (rel27-complement R) s t)
                   (not-cong (rel27-complement-lookup R s t)))
    (λ s t → refl {x = rel27-lookup R s t})
    (λ s t → not-involutive (rel27-lookup R s t))

rel27-complement-union : ∀ R S →
  rel27-complement (rel27-union R S) ≡
  rel27-intersect (rel27-complement R) (rel27-complement S)
rel27-complement-union R S =
  rel27-law (rel27-complement (rel27-union R S))
            (rel27-intersect (rel27-complement R) (rel27-complement S))
    (λ s t → trans (rel27-complement-lookup (rel27-union R S) s t)
                   (not-cong (rel27-union-lookup R S s t)))
    (λ s t → rel27-intersect-lookup (rel27-complement R) (rel27-complement S) s t)
    (λ s t → trans (bool-de-morgan-∨ (rel27-lookup R s t) (rel27-lookup S s t))
                   (∧-cong (sym (rel27-complement-lookup R s t))
                           (sym (rel27-complement-lookup S s t))))

rel27-complement-intersect : ∀ R S →
  rel27-complement (rel27-intersect R S) ≡
  rel27-union (rel27-complement R) (rel27-complement S)
rel27-complement-intersect R S =
  rel27-law (rel27-complement (rel27-intersect R S))
            (rel27-union (rel27-complement R) (rel27-complement S))
    (λ s t → trans (rel27-complement-lookup (rel27-intersect R S) s t)
                   (not-cong (rel27-intersect-lookup R S s t)))
    (λ s t → rel27-union-lookup (rel27-complement R) (rel27-complement S) s t)
    (λ s t → trans (bool-de-morgan-∧ (rel27-lookup R s t) (rel27-lookup S s t))
                   (∨-cong (sym (rel27-complement-lookup R s t))
                           (sym (rel27-complement-lookup S s t))))

--------------------------------------------------------------------------------
-- 4. 复合：结合律、分配律、单位元、零元（表层面）
--------------------------------------------------------------------------------

-- 复合的 lookup 与「成立」之间的换算。
compose-isYes→ : ∀ R S s t → isYes (compose-step R S s t) ≡ true →
                 Rel27-holds (rel27-compose R S) s t
compose-isYes→ R S s t h = trans (rel27-compose-lookup R S s t) h

compose-isYes← : ∀ R S s t → Rel27-holds (rel27-compose R S) s t →
                 isYes (compose-step R S s t) ≡ true
compose-isYes← R S s t h = trans (sym (rel27-compose-lookup R S s t)) h

-- 结合律（成立层面，两个方向）。
rel27-compose-assoc→ : ∀ R S T s t →
  Rel27-holds (rel27-compose (rel27-compose R S) T) s t →
  Rel27-holds (rel27-compose R (rel27-compose S T)) s t
rel27-compose-assoc→ R S T s t h =
  step (rel27-compose-holds→ (rel27-compose R S) T s t h)
  where
  step : ∃ (λ u → Rel27-holds (rel27-compose R S) s u × Rel27-holds T u t) →
         Rel27-holds (rel27-compose R (rel27-compose S T)) s t
  step (u , rs , tu) = step′ u tu (rel27-compose-holds→ R S s u rs)
    where
    step′ : (u : State27) (tu : Rel27-holds T u t) →
            ∃ (λ v → Rel27-holds R s v × Rel27-holds S v u) →
            Rel27-holds (rel27-compose R (rel27-compose S T)) s t
    step′ u tu (v , rv , svu) =
      rel27-compose-holds← R (rel27-compose S T) s t
        (v , rv , rel27-compose-holds← S T v t (u , svu , tu))

rel27-compose-assoc← : ∀ R S T s t →
  Rel27-holds (rel27-compose R (rel27-compose S T)) s t →
  Rel27-holds (rel27-compose (rel27-compose R S) T) s t
rel27-compose-assoc← R S T s t h =
  step (rel27-compose-holds→ R (rel27-compose S T) s t h)
  where
  step : ∃ (λ v → Rel27-holds R s v × Rel27-holds (rel27-compose S T) v t) →
         Rel27-holds (rel27-compose (rel27-compose R S) T) s t
  step (v , rv , st) = step′ v rv (rel27-compose-holds→ S T v t st)
    where
    step′ : (v : State27) (rv : Rel27-holds R s v) →
            ∃ (λ u → Rel27-holds S v u × Rel27-holds T u t) →
            Rel27-holds (rel27-compose (rel27-compose R S) T) s t
    step′ v rv (u , svu , tu) =
      rel27-compose-holds← (rel27-compose R S) T s t
        (u , rel27-compose-holds← R S s u (v , rv , svu) , tu)

-- ★ 复合的结合律（表层面）。
-- 逐点两个方向（isYes 层面）各自成一条引理；定律本体只是 rel27-law + bool-iff-eq。
compose-assoc-pt→ : ∀ R S T s t →
  isYes (compose-step (rel27-compose R S) T s t) ≡ true →
  isYes (compose-step R (rel27-compose S T) s t) ≡ true
compose-assoc-pt→ R S T s t h =
  compose-isYes← R (rel27-compose S T) s t
    (rel27-compose-assoc→ R S T s t
      (compose-isYes→ (rel27-compose R S) T s t h))

compose-assoc-pt← : ∀ R S T s t →
  isYes (compose-step R (rel27-compose S T) s t) ≡ true →
  isYes (compose-step (rel27-compose R S) T s t) ≡ true
compose-assoc-pt← R S T s t h =
  compose-isYes← (rel27-compose R S) T s t
    (rel27-compose-assoc← R S T s t
      (compose-isYes→ R (rel27-compose S T) s t h))

rel27-compose-assoc : ∀ R S T →
  rel27-compose (rel27-compose R S) T ≡ rel27-compose R (rel27-compose S T)
rel27-compose-assoc R S T =
  rel27-law _ _
    (λ s t → rel27-compose-lookup (rel27-compose R S) T s t)
    (λ s t → rel27-compose-lookup R (rel27-compose S T) s t)
    (λ s t → bool-iff-eq _ _ (compose-assoc-pt→ R S T s t) (compose-assoc-pt← R S T s t))

-- 并的成立判据。
rel27-union-holds→ : ∀ R S s t → Rel27-holds (rel27-union R S) s t →
                     Rel27-holds R s t ⊎ Rel27-holds S s t
rel27-union-holds→ R S s t h =
  ∨-holds→ _ _ (trans (sym (rel27-union-lookup R S s t)) h)

rel27-union-holds← : ∀ R S s t → (Rel27-holds R s t ⊎ Rel27-holds S s t) →
                     Rel27-holds (rel27-union R S) s t
rel27-union-holds← R S s t e =
  trans (rel27-union-lookup R S s t)
        (∨-holds← (rel27-lookup R s t) (rel27-lookup S s t) e)

-- 复合对并的右分配律（成立层面，两个方向）：R ∘ (S ∪ T) ≡ (R ∘ S) ∪ (R ∘ T)。
rel27-compose-distrʳ→ : ∀ R S T s t →
  Rel27-holds (rel27-compose R (rel27-union S T)) s t →
  Rel27-holds (rel27-union (rel27-compose R S) (rel27-compose R T)) s t
rel27-compose-distrʳ→ R S T s t h =
  step (rel27-compose-holds→ R (rel27-union S T) s t h)
  where
  step : ∃ (λ u → Rel27-holds R s u × Rel27-holds (rel27-union S T) u t) →
         Rel27-holds (rel27-union (rel27-compose R S) (rel27-compose R T)) s t
  step (u , ru , st) = step′ u ru (rel27-union-holds→ S T u t st)
    where
    step′ : (u : State27) → Rel27-holds R s u →
            (Rel27-holds S u t ⊎ Rel27-holds T u t) →
            Rel27-holds (rel27-union (rel27-compose R S) (rel27-compose R T)) s t
    step′ u ru (inj₁ su) =
      rel27-union-holds← (rel27-compose R S) (rel27-compose R T) s t
        (inj₁ (rel27-compose-holds← R S s t (u , ru , su)))
    step′ u ru (inj₂ ut) =
      rel27-union-holds← (rel27-compose R S) (rel27-compose R T) s t
        (inj₂ (rel27-compose-holds← R T s t (u , ru , ut)))

rel27-compose-distrʳ← : ∀ R S T s t →
  Rel27-holds (rel27-union (rel27-compose R S) (rel27-compose R T)) s t →
  Rel27-holds (rel27-compose R (rel27-union S T)) s t
rel27-compose-distrʳ← R S T s t h =
  step (rel27-union-holds→ (rel27-compose R S) (rel27-compose R T) s t h)
  where
  step : (Rel27-holds (rel27-compose R S) s t ⊎ Rel27-holds (rel27-compose R T) s t) →
         Rel27-holds (rel27-compose R (rel27-union S T)) s t
  step (inj₁ hRS) = goRS (rel27-compose-holds→ R S s t hRS)
    where
    goRS : ∃ (λ u → Rel27-holds R s u × Rel27-holds S u t) →
           Rel27-holds (rel27-compose R (rel27-union S T)) s t
    goRS (u , ru , su) =
      rel27-compose-holds← R (rel27-union S T) s t
        (u , ru , rel27-union-holds← S T u t (inj₁ su))
  step (inj₂ hRT) = goRT (rel27-compose-holds→ R T s t hRT)
    where
    goRT : ∃ (λ u → Rel27-holds R s u × Rel27-holds T u t) →
           Rel27-holds (rel27-compose R (rel27-union S T)) s t
    goRT (u , ru , ut) =
      rel27-compose-holds← R (rel27-union S T) s t
        (u , ru , rel27-union-holds← S T u t (inj₂ ut))

-- 右分配律（逐点，lookup 层面）。
compose-distrʳ-pt→ : ∀ R S T s t →
  isYes (compose-step R (rel27-union S T) s t) ≡ true →
  rel27-lookup (rel27-compose R S) s t ∨ rel27-lookup (rel27-compose R T) s t ≡ true
compose-distrʳ-pt→ R S T s t h =
  ∨-holds← _ _
    (rel27-union-holds→ (rel27-compose R S) (rel27-compose R T) s t
      (rel27-compose-distrʳ→ R S T s t
        (compose-isYes→ R (rel27-union S T) s t h)))

compose-distrʳ-pt← : ∀ R S T s t →
  rel27-lookup (rel27-compose R S) s t ∨ rel27-lookup (rel27-compose R T) s t ≡ true →
  isYes (compose-step R (rel27-union S T) s t) ≡ true
compose-distrʳ-pt← R S T s t h =
  compose-isYes← R (rel27-union S T) s t
    (rel27-compose-distrʳ← R S T s t
      (trans (rel27-union-lookup (rel27-compose R S) (rel27-compose R T) s t)
        h))

-- 复合对并的右分配律（表层面）。
rel27-compose-distrʳ : ∀ R S T →
  rel27-compose R (rel27-union S T) ≡
  rel27-union (rel27-compose R S) (rel27-compose R T)
rel27-compose-distrʳ R S T =
  rel27-law _ _
    (λ s t → rel27-compose-lookup R (rel27-union S T) s t)
    (λ s t → rel27-union-lookup (rel27-compose R S) (rel27-compose R T) s t)
    (λ s t → bool-iff-eq _ _ (compose-distrʳ-pt→ R S T s t) (compose-distrʳ-pt← R S T s t))

-- 复合对并的左分配律（成立层面，两个方向）：(R ∪ S) ∘ T ≡ (R ∘ T) ∪ (S ∘ T)。
rel27-compose-distrˡ→ : ∀ R S T s t →
  Rel27-holds (rel27-compose (rel27-union R S) T) s t →
  Rel27-holds (rel27-union (rel27-compose R T) (rel27-compose S T)) s t
rel27-compose-distrˡ→ R S T s t h =
  step (rel27-compose-holds→ (rel27-union R S) T s t h)
  where
  step : ∃ (λ u → Rel27-holds (rel27-union R S) s u × Rel27-holds T u t) →
         Rel27-holds (rel27-union (rel27-compose R T) (rel27-compose S T)) s t
  step (u , rs , tu) = step′ u tu (rel27-union-holds→ R S s u rs)
    where
    step′ : (u : State27) → Rel27-holds T u t →
            (Rel27-holds R s u ⊎ Rel27-holds S s u) →
            Rel27-holds (rel27-union (rel27-compose R T) (rel27-compose S T)) s t
    step′ u tu (inj₁ ru) =
      rel27-union-holds← (rel27-compose R T) (rel27-compose S T) s t
        (inj₁ (rel27-compose-holds← R T s t (u , ru , tu)))
    step′ u tu (inj₂ su) =
      rel27-union-holds← (rel27-compose R T) (rel27-compose S T) s t
        (inj₂ (rel27-compose-holds← S T s t (u , su , tu)))

rel27-compose-distrˡ← : ∀ R S T s t →
  Rel27-holds (rel27-union (rel27-compose R T) (rel27-compose S T)) s t →
  Rel27-holds (rel27-compose (rel27-union R S) T) s t
rel27-compose-distrˡ← R S T s t h =
  step (rel27-union-holds→ (rel27-compose R T) (rel27-compose S T) s t h)
  where
  step : (Rel27-holds (rel27-compose R T) s t ⊎ Rel27-holds (rel27-compose S T) s t) →
         Rel27-holds (rel27-compose (rel27-union R S) T) s t
  step (inj₁ hRT) = goRT (rel27-compose-holds→ R T s t hRT)
    where
    goRT : ∃ (λ u → Rel27-holds R s u × Rel27-holds T u t) →
           Rel27-holds (rel27-compose (rel27-union R S) T) s t
    goRT (u , ru , tu) =
      rel27-compose-holds← (rel27-union R S) T s t
        (u , rel27-union-holds← R S s u (inj₁ ru) , tu)
  step (inj₂ hST) = goST (rel27-compose-holds→ S T s t hST)
    where
    goST : ∃ (λ u → Rel27-holds S s u × Rel27-holds T u t) →
           Rel27-holds (rel27-compose (rel27-union R S) T) s t
    goST (u , su , tu) =
      rel27-compose-holds← (rel27-union R S) T s t
        (u , rel27-union-holds← R S s u (inj₂ su) , tu)

-- 左分配律（逐点，lookup 层面）。
compose-distrˡ-pt→ : ∀ R S T s t →
  isYes (compose-step (rel27-union R S) T s t) ≡ true →
  rel27-lookup (rel27-compose R T) s t ∨ rel27-lookup (rel27-compose S T) s t ≡ true
compose-distrˡ-pt→ R S T s t h =
  ∨-holds← _ _
    (rel27-union-holds→ (rel27-compose R T) (rel27-compose S T) s t
      (rel27-compose-distrˡ→ R S T s t
        (compose-isYes→ (rel27-union R S) T s t h)))

compose-distrˡ-pt← : ∀ R S T s t →
  rel27-lookup (rel27-compose R T) s t ∨ rel27-lookup (rel27-compose S T) s t ≡ true →
  isYes (compose-step (rel27-union R S) T s t) ≡ true
compose-distrˡ-pt← R S T s t h =
  compose-isYes← (rel27-union R S) T s t
    (rel27-compose-distrˡ← R S T s t
      (trans (rel27-union-lookup (rel27-compose R T) (rel27-compose S T) s t)
        h))

-- 复合对并的左分配律（表层面）。
rel27-compose-distrˡ : ∀ R S T →
  rel27-compose (rel27-union R S) T ≡
  rel27-union (rel27-compose R T) (rel27-compose S T)
rel27-compose-distrˡ R S T =
  rel27-law _ _
    (λ s t → rel27-compose-lookup (rel27-union R S) T s t)
    (λ s t → rel27-union-lookup (rel27-compose R T) (rel27-compose S T) s t)
    (λ s t → bool-iff-eq _ _ (compose-distrˡ-pt→ R S T s t) (compose-distrˡ-pt← R S T s t))

-- 单位元（表层面）：恒等关系是复合的左单位元。
compose-unitˡ-pt→ : ∀ R s t →
  isYes (compose-step rel27-id R s t) ≡ true → rel27-lookup R s t ≡ true
compose-unitˡ-pt→ R s t h =
  rel27-compose-idˡ→ R s t (compose-isYes→ rel27-id R s t h)

compose-unitˡ-pt← : ∀ R s t →
  rel27-lookup R s t ≡ true → isYes (compose-step rel27-id R s t) ≡ true
compose-unitˡ-pt← R s t h =
  compose-isYes← rel27-id R s t (rel27-compose-idˡ← R s t h)

rel27-compose-unitˡ : ∀ R → rel27-compose rel27-id R ≡ R
rel27-compose-unitˡ R =
  rel27-law _ _
    (λ s t → rel27-compose-lookup rel27-id R s t)
    (λ s t → refl {x = rel27-lookup R s t})
    (λ s t → bool-iff-eq _ _ (compose-unitˡ-pt→ R s t) (compose-unitˡ-pt← R s t))

-- 单位元（表层面）：恒等关系是复合的右单位元。
compose-unitʳ-pt→ : ∀ R s t →
  isYes (compose-step R rel27-id s t) ≡ true → rel27-lookup R s t ≡ true
compose-unitʳ-pt→ R s t h =
  rel27-compose-idʳ→ R s t (compose-isYes→ R rel27-id s t h)

compose-unitʳ-pt← : ∀ R s t →
  rel27-lookup R s t ≡ true → isYes (compose-step R rel27-id s t) ≡ true
compose-unitʳ-pt← R s t h =
  compose-isYes← R rel27-id s t (rel27-compose-idʳ← R s t h)

rel27-compose-unitʳ : ∀ R → rel27-compose R rel27-id ≡ R
rel27-compose-unitʳ R =
  rel27-law _ _
    (λ s t → rel27-compose-lookup R rel27-id s t)
    (λ s t → refl {x = rel27-lookup R s t})
    (λ s t → bool-iff-eq _ _ (compose-unitʳ-pt→ R s t) (compose-unitʳ-pt← R s t))

-- 零元（表层面）：零关系是复合的左零元。
compose-zeroˡ-empty : ∀ R s t → isYes (compose-step rel27-zero R s t) ≡ true → ⊥
compose-zeroˡ-empty R s t h = empty (isYes-holds (compose-step rel27-zero R s t) h)
  where
  empty : ∃ (λ k → Rel27-holds rel27-zero s (st27-decode k) ×
                   Rel27-holds R (st27-decode k) t) → ⊥
  empty (k , z , r) = rel27-zero-not s (st27-decode k) z

rel27-compose-zeroˡ : ∀ R → rel27-compose rel27-zero R ≡ rel27-zero
rel27-compose-zeroˡ R =
  rel27-law _ _
    (λ s t → rel27-compose-lookup rel27-zero R s t)
    (λ s t → rel27-zero-lookup s t)
    (λ s t → bool-iff-eq _ _
      (λ h → ⊥-elim (compose-zeroˡ-empty R s t h))
      (λ h → ⊥-elim (rel27-false≢true h)))

-- 零元（表层面）：零关系是复合的右零元。
compose-zeroʳ-empty : ∀ R s t → isYes (compose-step R rel27-zero s t) ≡ true → ⊥
compose-zeroʳ-empty R s t h = empty (isYes-holds (compose-step R rel27-zero s t) h)
  where
  empty : ∃ (λ k → Rel27-holds R s (st27-decode k) ×
                   Rel27-holds rel27-zero (st27-decode k) t) → ⊥
  empty (k , r , z) = rel27-zero-not (st27-decode k) t z

rel27-compose-zeroʳ : ∀ R → rel27-compose R rel27-zero ≡ rel27-zero
rel27-compose-zeroʳ R =
  rel27-law _ _
    (λ s t → rel27-compose-lookup R rel27-zero s t)
    (λ s t → rel27-zero-lookup s t)
    (λ s t → bool-iff-eq _ _
      (λ h → ⊥-elim (compose-zeroʳ-empty R s t h))
      (λ h → ⊥-elim (rel27-false≢true h)))

--------------------------------------------------------------------------------
-- 5. 逆关系（表层面）
--------------------------------------------------------------------------------

rel27-converse : Rel27 → Rel27
rel27-converse R = rel27-from-pred (λ s t → rel27-lookup R t s)

rel27-converse-lookup : ∀ R s t →
  rel27-lookup (rel27-converse R) s t ≡ rel27-lookup R t s
rel27-converse-lookup R s t = rel27-from-pred-lookup (λ a b → rel27-lookup R b a) s t

rel27-converse² : ∀ R → rel27-converse (rel27-converse R) ≡ R
rel27-converse² R =
  rel27-law _ _
    (λ s t → rel27-converse-lookup (rel27-converse R) s t)
    (λ s t → refl {x = rel27-lookup R s t})
    (λ s t → rel27-converse-lookup R t s)

-- 逆关系保并 / 保交（逐点，lookup 层面）。
converse-union-pt : ∀ R S s t →
  rel27-lookup (rel27-union R S) t s ≡
  rel27-lookup (rel27-converse R) s t ∨ rel27-lookup (rel27-converse S) s t
converse-union-pt R S s t =
  trans (rel27-union-lookup R S t s)
    (∨-cong (sym (rel27-converse-lookup R s t)) (sym (rel27-converse-lookup S s t)))

converse-intersect-pt : ∀ R S s t →
  rel27-lookup (rel27-intersect R S) t s ≡
  rel27-lookup (rel27-converse R) s t ∧ rel27-lookup (rel27-converse S) s t
converse-intersect-pt R S s t =
  trans (rel27-intersect-lookup R S t s)
    (∧-cong (sym (rel27-converse-lookup R s t)) (sym (rel27-converse-lookup S s t)))

rel27-converse-union : ∀ R S →
  rel27-converse (rel27-union R S) ≡
  rel27-union (rel27-converse R) (rel27-converse S)
rel27-converse-union R S =
  rel27-law _ _
    (λ s t → rel27-converse-lookup (rel27-union R S) s t)
    (λ s t → rel27-union-lookup (rel27-converse R) (rel27-converse S) s t)
    (λ s t → converse-union-pt R S s t)

rel27-converse-intersect : ∀ R S →
  rel27-converse (rel27-intersect R S) ≡
  rel27-intersect (rel27-converse R) (rel27-converse S)
rel27-converse-intersect R S =
  rel27-law _ _
    (λ s t → rel27-converse-lookup (rel27-intersect R S) s t)
    (λ s t → rel27-intersect-lookup (rel27-converse R) (rel27-converse S) s t)
    (λ s t → converse-intersect-pt R S s t)

-- 反序保复合（成立层面，两个方向）：(R ∘ S)⌝ ≡ S⌝ ∘ R⌝。
rel27-converse-compose→ : ∀ R S s t →
  Rel27-holds (rel27-converse (rel27-compose R S)) s t →
  Rel27-holds (rel27-compose (rel27-converse S) (rel27-converse R)) s t
rel27-converse-compose→ R S s t h =
  step (rel27-compose-holds→ R S t s (swapped R S s t h))
  where
  swapped : ∀ R S s t →
            Rel27-holds (rel27-converse (rel27-compose R S)) s t →
            Rel27-holds (rel27-compose R S) t s
  swapped R S s t h = trans (sym (rel27-converse-lookup (rel27-compose R S) s t)) h
  step : ∃ (λ u → Rel27-holds R t u × Rel27-holds S u s) →
         Rel27-holds (rel27-compose (rel27-converse S) (rel27-converse R)) s t
  step (u , rtu , sus) =
    rel27-compose-holds← (rel27-converse S) (rel27-converse R) s t
      (u , trans (rel27-converse-lookup S s u) sus ,
              trans (rel27-converse-lookup R u t) rtu)

rel27-converse-compose← : ∀ R S s t →
  Rel27-holds (rel27-compose (rel27-converse S) (rel27-converse R)) s t →
  Rel27-holds (rel27-converse (rel27-compose R S)) s t
rel27-converse-compose← R S s t h =
  back (rel27-compose-holds→ (rel27-converse S) (rel27-converse R) s t h)
  where
  held : (u : State27) → Rel27-holds (rel27-converse S) s u →
         Rel27-holds (rel27-converse R) u t → Rel27-holds (rel27-compose R S) t s
  held u sus rut =
    rel27-compose-holds← R S t s
      (u , trans (sym (rel27-converse-lookup R u t)) rut ,
              trans (sym (rel27-converse-lookup S s u)) sus)
  back : ∃ (λ u → Rel27-holds (rel27-converse S) s u ×
                   Rel27-holds (rel27-converse R) u t) →
         Rel27-holds (rel27-converse (rel27-compose R S)) s t
  back (u , sus , rut) =
    trans (rel27-converse-lookup (rel27-compose R S) s t) (held u sus rut)

-- 反序保复合（逐点，lookup / isYes 层面）。
converse-compose-pt→ : ∀ R S s t →
  rel27-lookup (rel27-compose R S) t s ≡ true →
  isYes (compose-step (rel27-converse S) (rel27-converse R) s t) ≡ true
converse-compose-pt→ R S s t h =
  compose-isYes← (rel27-converse S) (rel27-converse R) s t
    (rel27-converse-compose→ R S s t
      (trans (rel27-converse-lookup (rel27-compose R S) s t) h))

converse-compose-pt← : ∀ R S s t →
  isYes (compose-step (rel27-converse S) (rel27-converse R) s t) ≡ true →
  rel27-lookup (rel27-compose R S) t s ≡ true
converse-compose-pt← R S s t h =
  trans (sym (rel27-converse-lookup (rel27-compose R S) s t))
    (rel27-converse-compose← R S s t
      (compose-isYes→ (rel27-converse S) (rel27-converse R) s t h))

-- 反序保复合（表层面）。
rel27-converse-compose : ∀ R S →
  rel27-converse (rel27-compose R S) ≡
  rel27-compose (rel27-converse S) (rel27-converse R)
rel27-converse-compose R S =
  rel27-law _ _
    (λ s t → rel27-converse-lookup (rel27-compose R S) s t)
    (λ s t → rel27-compose-lookup (rel27-converse S) (rel27-converse R) s t)
    (λ s t → bool-iff-eq _ _ (converse-compose-pt→ R S s t) (converse-compose-pt← R S s t))

-- 恒等关系的逆是自身（逐点 + 表层面）。
converse-id-pt : ∀ s t → rel27-lookup rel27-id t s ≡ rel27-lookup rel27-id s t
converse-id-pt s t =
  bool-iff-eq _ _
    (λ h → rel27-id-holds← s t (sym (rel27-id-holds→ t s h)))
    (λ h → rel27-id-holds← t s (sym (rel27-id-holds→ s t h)))

rel27-converse-id : rel27-converse rel27-id ≡ rel27-id
rel27-converse-id =
  rel27-law _ _
    (λ s t → rel27-converse-lookup rel27-id s t)
    (λ s t → refl {x = rel27-lookup rel27-id s t})
    (λ s t → converse-id-pt s t)
