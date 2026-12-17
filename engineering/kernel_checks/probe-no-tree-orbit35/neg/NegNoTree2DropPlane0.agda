{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | CheckOrbit35NoTree2 — 轨道 35「不存树」原型的零-with 版（2026-12-17，第三次改型）。
-- 与 12-15 版（CheckOrbit35NoTree）用同一份紧凑数据（Orbit35NoTreeLineData：13 个平面型 + 6 个直线型）。
--   【实测更正（2026-12-17，probe_v1_bisect.py）】12-15 版在 2 GB 堆上爆堆（累计分配 64.95 GB），
--   死于根部一处 `rootBuild with rootKids`，发生在类型检查阶段——搜索求值、荒谬子句都没走到；
--   同一位置换成显式辅助函数 3.9 秒通过。脊柱上的 with 与按名重算的 picksFromSlot 对检查与求值都无碍：
--   只改根部一处，12-15 版全文 25.1 秒编过，与本件相同。所以零-with 不是让原型编过的必要条件；
--   本件保留零-with 写法，下面三条是「这样写要守什么」（本件第二版各撞一条）：
--   ① 辅助函数必须放在调用方之前——Agda 名字先声明后使用，-step 提取会前向引用（第二版撞 [NotInScope]）。
--   ② 真·互递归（buildChild↔bc-step）调序救不了——把 findLeaf 结果当显式参数传进 buildChild、
--     在子句头分支，燃料照旧结构递减，单函数收掉；firstJust 同理带 r 累积参数。
--   ③ 计数与挑选不能拆成两个递归——决策影响类型索引（Fin m）时，索引必须由递归自己产出：
--     picksOf 一趟返回 Σ ℕ (λ m → Picks p Sel m)，计数由分支直接给出（否则卡在中性项上）。
--   【开销在哪（probe_cost_split.py）】全部定义的类型检查 4.2 秒；搜索的头求值约 7.3 秒（3,789 节点）；
--   荒谬子句 `rootHasTree ()` 的空性检查约 16 秒——后者是写法开销：改写为先 cong headTag 化到 1 ≡ 0
--   只要 13.4 秒（探针 D）。本件保持原样，没有采用改写。
-- 仍然：不导入 Heavy35 主模块 / Parts（只用 BT / upto / leaf′ / bt-sound 与 Heavy35Data 的轨道数据）；
-- 0 postulate / 0 洞 / 0 REWRITE / 0 with。目标定理与现有分册同型：
-- V₃₅-bound-no-tree2 : ∀ r → RankLE … → 12 ≤ r。
module NegNoTree2DropPlane0 where

-- 篡改：平面扫描跳过 0 号平面型（该型永不产生叶子）。
-- Python 预测（neg_predict.py）：立刻不完备——11 节点 / 0 叶，卡在 (0,0,0,0,0,0,0,0,0,0,0)。
-- 预期：rc=42、恰一个 error、位置在 rootHasTree 的定义上、NotInScope=0。

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; m≤m+n; +-suc; _≤?_)
open import Data.Fin using (Fin; toℕ; fromℕ; fromℕ<; inject₁) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Sovereign.Base.Trit using (Trit; T₀; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (rank-ix)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
  using (BPath; ε; _▷_; path-nth; BT; leaf′; node; bt-sound; kids; kids-tab; upto; emb)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3
open import Orbit35NoTreeLineData

--------------------------------------------------------------------------------
-- 有限查找（零 with：决策值当显式参数，子句头模式匹配；辅助函数一律在调用方之前）。
--------------------------------------------------------------------------------

lookup-tail : ∀ {N s} (Sel : Fin (suc s) → Fin N) (i : Fin N) →
              Maybe (Σ (Fin s) (λ q → Sel (fsuc q) ≡ i)) →
              Maybe (Σ (Fin (suc s)) (λ q → Sel q ≡ i))
lookup-tail Sel i (just (q , e)) = just (fsuc q , e)
lookup-tail Sel i nothing = nothing

-- 首格命中与否由参数给出；尾查表只算一次
lookup-step : ∀ {N s} (Sel : Fin (suc s) → Fin N) (i : Fin N) →
              Dec (i ≡ Sel fzero) → Maybe (Σ (Fin s) (λ q → Sel (fsuc q) ≡ i)) →
              Maybe (Σ (Fin (suc s)) (λ q → Sel q ≡ i))
lookup-step Sel i (yes e) _ = just (fzero , sym e)
lookup-step Sel i (no _) tail = lookup-tail Sel i tail

lookupProof : ∀ {N s} (Sel : Fin s → Fin N) (i : Fin N) →
              Maybe (Σ (Fin s) (λ q → Sel q ≡ i))
lookupProof {s = zero} Sel i = nothing
lookupProof {s = suc s} Sel i =
  lookup-step Sel i (i ≟ Sel fzero) (lookupProof (λ q → Sel (fsuc q)) i)

record Picks {N j s} (p : BPath N j) (Sel : Fin s → Fin N) (m : ℕ) : Set where
  constructor picks
  field
    pos : Fin m → Fin j
    tag : Fin m → Fin s
    pos-inj : ∀ q q′ → pos q ≡ pos q′ → q ≡ q′
    match : ∀ q → Sel (tag q) ≡ path-nth p (pos q)
open Picks

picksStep : ∀ {N j s} (p : BPath N j) (Sel : Fin s → Fin N) (i : Fin N) →
           Maybe (Σ (Fin s) (λ q → Sel q ≡ i)) →
           Σ ℕ (λ m → Picks p Sel m) →
           Σ ℕ (λ m → Picks (p ▷ i) Sel m)
-- 这格不在表里：计数不变，格子整体下移一位
picksStep p Sel i nothing (k , pk) =
  k , picks (λ q → fsuc (pos pk q))
            (tag pk)
            (λ q q′ e → pos-inj pk q q′ (suc-injective e))
            (λ q → match pk q)
-- 这格命中了 t：计数加一，新格排最前
picksStep p Sel i (just (t , e)) (k , pk) =
  suc k , picks (λ { fzero → fzero ; (fsuc q) → fsuc (pos pk q) })
                (λ { fzero → t ; (fsuc q) → tag pk q })
                (λ { fzero fzero e′ → refl
                   ; fzero (fsuc q′) ()
                   ; (fsuc q) fzero ()
                   ; (fsuc q) (fsuc q′) e′ → cong fsuc (pos-inj pk q q′ (suc-injective e′)) })
                (λ { fzero → e ; (fsuc q) → match pk q })

-- 一趟递归同时给出计数与挑选：计数是 Σ 的第一分量，由分支直接产出（不卡索引）；
-- 尾递归结果按参数共享。零 with。
picksOf : ∀ {N j s} (p : BPath N j) (Sel : Fin s → Fin N) → Σ ℕ (λ m → Picks p Sel m)
picksOf ε Sel = zero , picks (λ ()) (λ ()) (λ ()) (λ ())
picksOf (p ▷ i) Sel = picksStep p Sel i (lookupProof Sel i) (picksOf p Sel)

--------------------------------------------------------------------------------
-- 紧凑叶子分类：先试 13 个共享平面块，再试 6 个直线型。决策当显式参数，无 with。
--------------------------------------------------------------------------------

planeLeaf : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) (i : Fin 13) →
            12 ≤ proj₁ (picksOf p (planeSel i)) + planeHB i →
            BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
planeLeaf p b i h =
  leaf′ (planeA i) (Picks.pos pk) (Picks.pos-inj pk)
    (λ q → planeSel i (Picks.tag pk q))
    (λ q → sym (Picks.match pk q))
    (λ c q → planeOrth i (Picks.tag pk q) c)
    (planeHB i) (planeHyp i) h
  where
  pk = proj₂ (picksOf p (planeSel i))

tryPlane-dec : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) (i : Fin 13) →
               Dec (12 ≤ proj₁ (picksOf p (planeSel i)) + planeHB i) →
               Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b)
tryPlane-dec p b i (yes h) = just (planeLeaf p b i h)
tryPlane-dec p b i (no _) = nothing

tryPlane : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) (i : Fin 13) →
           Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b)
tryPlane p b i = tryPlane-dec p b i (12 ≤? proj₁ (picksOf p (planeSel i)) + planeHB i)

lineLeaf : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) (i : Fin 6) →
           12 ≤ proj₁ (picksOf p (lineSel i)) + lineHB i →
           BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lineLeaf p b i h =
  leaf′ (lineA i) (Picks.pos pk) (Picks.pos-inj pk)
    (λ q → lineSel i (Picks.tag pk q))
    (λ q → sym (Picks.match pk q))
    (λ { fzero → λ q → lineOrth i (Picks.tag pk q) })
    (lineHB i) (lineHyp i) h
  where
  pk = proj₂ (picksOf p (lineSel i))

tryLine-dec : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) (i : Fin 6) →
              Dec (12 ≤ proj₁ (picksOf p (lineSel i)) + lineHB i) →
              Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b)
tryLine-dec p b i (yes h) = just (lineLeaf p b i h)
tryLine-dec p b i (no _) = nothing

tryLine : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) (i : Fin 6) →
          Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b)
tryLine p b i = tryLine-dec p b i (12 ≤? proj₁ (picksOf p (lineSel i)) + lineHB i)

orbit35AllFin : (n : ℕ) → List (Fin n)
orbit35AllFin zero = []
orbit35AllFin (suc n) = fzero ∷ map fsuc (orbit35AllFin n)

-- 有限扫描：r 是上一个候选的查询结果（入口传 nothing）。命中即返；
-- 没命中就把当前头的查询结果带给尾巴——单函数、结构递归，零 with。
firstJust : ∀ {A B : Set} (xs : List A) (f : A → Maybe B) (r : Maybe B) → Maybe B
firstJust [] f r = r
firstJust (x ∷ xs) f (just y) = just y
firstJust (x ∷ xs) f nothing = firstJust xs f (f x)

findLeaf-step : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) →
                Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b) →
                Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b)
findLeaf-step p b (just t) = just t
findLeaf-step p b nothing = firstJust (orbit35AllFin 6) (tryLine p b) nothing

-- 【负控制篡改】跳过某个平面型：该型永不产生叶子
skipPlane : ∀ {A : Set} (k : Fin 13) (i : Fin 13) → Maybe A → Maybe A
skipPlane k i r with k ≟ i
... | yes _ = nothing
... | no _ = r

findLeaf : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) →
           Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b)
findLeaf p b = findLeaf-step p b (firstJust (orbit35AllFin 13) (λ i → skipPlane fzero i (tryPlane p b i)) nothing)

--------------------------------------------------------------------------------
-- 按燃料递归的构造器。findLeaf 的结果由调用方算好传入——这是零 with 的代价：
-- 每个决策点（命中/没命中）都在子句头模式匹配，不做 mid-expression 分支。
-- 燃料不变式 suc j + fuel ≡ 12（fuel = 11 − j）：节点最深第 10 层、叶子最深第 11 层，
-- 与实测树形（2,663 叶 / 3,789 节点 / 深度 11）严丝合缝。
--------------------------------------------------------------------------------

bothJust : ∀ {A B : Set} → Maybe A → Maybe B → Maybe (A × B)
bothJust (just x) (just y) = just (x , y)
bothJust nothing _ = nothing
bothJust (just _) nothing = nothing

buildKids : (n : ℕ) (P : Fin (suc n) → Set) →
            (∀ q → Maybe (P q)) → Maybe (kids n P)
buildKids zero P run = run fzero
buildKids (suc n) P run =
  bothJust (run (fromℕ (suc n))) (buildKids n (λ q → P (inject₁ q)) (λ q → run (inject₁ q)))

parent-expand : ∀ (j f : ℕ) → suc j + suc (suc f) ≡ suc (suc (suc (j + f)))
parent-expand j f = trans (+-suc (suc j) (suc f)) (cong (λ n → suc (suc n)) (+-suc j f))

node-height : ∀ {j f} → suc j + suc (suc f) ≡ 12 → suc (suc j) < 12
node-height {j} {f} h =
  subst (λ n → suc (suc (suc j)) ≤ n) (trans (sym (parent-expand j f)) h)
    (s≤s (s≤s (s≤s (m≤m+n j f))))

fuel-step : ∀ {j f} → suc j + suc (suc f) ≡ 12 → suc (suc j) + suc f ≡ 12
fuel-step {j} {f} h = trans (sym (+-suc (suc j) (suc f))) h

childBT : ∀ {j} (p : BPath 13 j) (i : Fin 13) → Fin (suc (toℕ i)) → Set
childBT {j = j} p i q = BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅
  (suc j) (p ▷ (emb i q)) (suc (toℕ (emb i q)))

-- upto 的 Maybe 版：孩子表全齐才挂节点
bk-step : ∀ {N L d} {ω : Fin N → Fin d → Trit} {Y Z : Set} {T : Fin d → Y → Z → Trit}
           {j : ℕ} {p : BPath N j} {m : Fin N} →
          (hl : suc (suc j) < L) →
          Maybe (kids (toℕ m) (λ q → BT N L d ω Y Z T (suc (suc j)) ((p ▷ m) ▷ (emb m q)) (suc (toℕ (emb m q))))) →
          Maybe (BT N L d ω Y Z T (suc j) (p ▷ m) (suc (toℕ m)))
bk-step hl (just ks) = just (upto hl ks)
bk-step hl nothing = nothing

buildChild : ∀ {j} (fuel : ℕ) (p : BPath 13 j) (i : Fin 13) →
             suc j + fuel ≡ 12 →
             Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) (p ▷ i) (suc (toℕ i))) →
             Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) (p ▷ i) (suc (toℕ i)))
-- 燃料 0/1：没空间展开孩子，调用方查好的叶子结果就是答案
buildChild zero p i h lf = lf
buildChild (suc zero) p i h lf = lf
-- 燃料 ≥ 2：叶子命中直接过；没命中才展开孩子表（每个孩子的叶子查询也只算一次）
buildChild (suc (suc f)) p i h (just t) = just t
buildChild (suc (suc f)) p i h nothing =
  bk-step (node-height h)
          (buildKids (toℕ i) (childBT (p ▷ i) i)
                     (λ q → buildChild (suc f) (p ▷ i) (emb i q) (fuel-step h)
                                       (findLeaf ((p ▷ i) ▷ (emb i q))
                                                 (suc (toℕ (emb i q))))))

rootP : Fin 13 → Set
rootP i = BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ i) (suc (toℕ i))

rootKids : Maybe (kids 12 rootP)
rootKids = buildKids 12 rootP (λ i → buildChild 11 ε i refl (findLeaf (ε ▷ i) (suc (toℕ i))))

rootBuild-step : Maybe (kids 12 rootP) → Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13)
rootBuild-step (just ks) = just (node (s≤s (s≤s z≤n)) (λ i h → kids-tab 12 rootP ks i))
rootBuild-step nothing = nothing

rootBuild : Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13)
rootBuild = rootBuild-step rootKids

-- 根上的搜索必须成功。内核接受这个荒谬子句前要求出 rootBuild 的头（每个节点都分类到叶子为止），
-- 再驳倒 refl 等候选；后者约 16 秒、前者约 7 秒（见文件头的【开销在哪】）。
rootHasTree : rootBuild ≢ nothing
rootHasTree ()

getTree : ∀ {A : Set} (m : Maybe A) → m ≢ nothing → A
getTree (just x) _ = x
getTree nothing h = ⊥-elim (h refl)

tree₃₅-no-tree2 : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13
tree₃₅-no-tree2 = getTree rootBuild rootHasTree

V₃₅-bound-no-tree2 : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) r → 12 ≤ r
V₃₅-bound-no-tree2 r ρ = bt-sound ω₃₅ (Pos 3) (Out 3) T₃₅ fzero cov₃₅ tree₃₅-no-tree2 r (rank-ix B₃₅ ρ)
