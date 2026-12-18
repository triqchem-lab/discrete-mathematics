{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | NoTreeBuild — d 通用的「不存树」回溯树构造器（库外检查件, 2026-12-17; 校准计划 .zcode/plans/plan-calib-151-286.md）。
--
-- 数学背景
--   F-T8d（d = 4、5 的回溯条目）按片存树做不到（PROVEN §四十: 约 5.3 GB 源码）。轨道 35 的校准件（PROVEN §四十二）
--   说明可以不存树: 只存每个「型」的最短数据, 由内核自己把搜索重放一遍。本件把那个手写件里与轨道无关的部分
--   做成按 N、L、d 与型表参数化的模块 Build, 轨道 35 / 151 / 286 共用同一个构造器。
--   · 型 i = 证书叶子拾起的候选方向张成的子空间 U_i（秩 rk）; 叶子的泛函 A_i 是 U_i 的零化子的基（e_i = d − rk 行）;
--     Sel_i = 落在 U_i 里的候选, 也就是与 A_i 正交的候选。界 hb_i。
--   · 闭叶规则: 路径上候选落在 Sel_i 里的格数 m 满足 m + hb_i ≥ L 就闭叶
--     （M49 的 leaf′: 位置互不相同、与 A_i 正交、L ≤ m + hb_i）; 否则展开全部下标不增的孩子。可靠性不变——就是 bt-sound。
--   · 完备性不由类型保证, 由「根上的搜索必须成功」保证: rootHasTree : rootBuild ≢ nothing。内核接受这个荒谬子句前
--     要把整个搜索求值出来, 所以搜索不完备就编不过（轨道 35 的负控制: 去掉承重的型 → [ShouldBeEmpty]）。
--   · 型表的 Sel 不靠信任: tySelOk 逐格对账 tySel i q ≡ orth? (tyE i) d (tyA i) (ω q)
--     （Sel 恰等于被 A 零化的候选, 多一个、少一个都拒）; 叶子的正交性义务 orth 由通用引理 orth-sound 从对账结果推出。
--   · 读数: statsFrom 一趟数出树的节点、叶子、最深; 检查件把结果与跑前登记的 Python 读数对账。
--
-- 本件给出的（都是通用的, 不含任何轨道数据）
--   §1 布尔小件与可靠性引理 allTrue-sound / orth-sound / tabEq
--   §2 与型表无关的搜索小件（allFin / firstJust / withDec / bothJust / buildKids / bk-step / 燃料算术 / getTree / Stats）
--   §3 模块 Build: 参数 (N′ L″ d) ω Y Z T K tyE tyA tySel tySelOk tyHB tyHyp; 给出 rootBuild / boundOf / statsOf
--
-- 诚实边界
--   · 只是构造器: 定理说的是「T 至少 L 项」, T 是不是证书里那条轨道的张量由数据模块的对账与证书核对器负责。
--   · 计时与内存不在这里: 见校准目录的 README。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: BT·BPath·path-nth·leaf′·node·kids·kids-tab·upto·emb·bt-sound(TensorRankBacktrackGF3, M49) /
--   sumFin(GF3LaplacianN) / RankLE(TensorRankIndexGF3, M22) / Trit(Base) / allFin(Algebra/Complexity/Tableau-Clauses; 库里已有, 不重写) /
--   stdlib Bool·Nat·Fin·List·Maybe·PropEq。
--   写法沿用 CheckOrbit35NoTree2（轨道 35 校准件）: 零 with, 决策值当显式参数、子句头分支, 辅助函数在调用方之前。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module NoTreeBuild where

open import Data.Unit using (⊤; tt)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (m≤m+n; +-suc; _≤?_; _<?_)
open import Data.Fin using (Fin; toℕ; fromℕ; fromℕ<; inject₁) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (suc-injective)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
  using (BPath; ε; _▷_; path-nth; BT; leaf; leaf′; node; bt-sound; kids; kids-tab; upto; emb)
open import Sovereign.Algebra.Complexity.Tableau-Clauses using (allFin)

--------------------------------------------------------------------------------
-- §1 布尔小件与可靠性引理
--------------------------------------------------------------------------------

-- false ≡ true 是空类型。不用荒谬模式: 沿等式把 ⊤ 运到 ⊥ 再消去（cubical 下稳妥, 不触发空性检查）
absurd-bool : {A : Set} → false ≡ true → A
absurd-bool {A} h = ⊥-elim (subst (λ b → if b then ⊥ else ⊤) h tt)

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ c = c
false ∧ c = false

∧-fst : ∀ b c → b ∧ c ≡ true → b ≡ true
∧-fst true c h = refl
∧-fst false c h = h

∧-snd : ∀ b c → b ∧ c ≡ true → c ≡ true
∧-snd true c h = h
∧-snd false c h = absurd-bool h

isT₀ : Trit → Bool
isT₀ T₀ = true
isT₀ T₁ = false
isT₀ T₂ = false

isT₀-sound : ∀ t → isT₀ t ≡ true → t ≡ T₀
isT₀-sound T₀ h = refl
isT₀-sound T₁ h = absurd-bool h
isT₀-sound T₂ h = absurd-bool h

-- 一张布尔表全是 true 吗
allTrue? : (n : ℕ) → (Fin n → Bool) → Bool
allTrue? zero g = true
allTrue? (suc n) g = g fzero ∧ allTrue? n (λ q → g (fsuc q))

-- ★ 表说「全 true」就逐项是 true（对 n 归纳）
allTrue-sound : ∀ (n : ℕ) (g : Fin n → Bool) → allTrue? n g ≡ true → ∀ q → g q ≡ true
allTrue-sound zero g h ()
allTrue-sound (suc n) g h fzero = ∧-fst (g fzero) (allTrue? n (λ q → g (fsuc q))) h
allTrue-sound (suc n) g h (fsuc q) =
  allTrue-sound n (λ q → g (fsuc q)) (∧-snd (g fzero) (allTrue? n (λ q → g (fsuc q))) h) q

-- 一行泛函 a 与候选 w 正交吗: 缩合是 T₀（不是「逐项乘积为零」——和可以为零而乘积不为零）
row? : (d : ℕ) (a : Fin d → Trit) (w : Fin d → Trit) → Bool
row? d a w = isT₀ (sumFin (λ k → a k ⊗ w k))

-- 被一组泛函 A 零化的候选: 每一行都与 w 正交
orth? : (e d : ℕ) (A : Fin e → Fin d → Trit) (w : Fin d → Trit) → Bool
orth? e d A w = allTrue? e (λ c → row? d (A c) w)

-- ★ orth? 说零化就真的零化: 每一行与 w 的缩合是 T₀
orth-sound : ∀ (e d : ℕ) (A : Fin e → Fin d → Trit) (w : Fin d → Trit) (c : Fin e) →
             orth? e d A w ≡ true → sumFin (λ k → A c k ⊗ w k) ≡ T₀
orth-sound e d A w c h =
  isT₀-sound (sumFin (λ k → A c k ⊗ w k)) (allTrue-sound e (λ c → row? d (A c) w) h c)

-- 两个布尔相等吗
eqB : Bool → Bool → Bool
eqB true true = true
eqB true false = false
eqB false true = false
eqB false false = true

eqB-sound : ∀ a b → eqB a b ≡ true → a ≡ b
eqB-sound true true h = refl
eqB-sound true false h = absurd-bool h
eqB-sound false true h = absurd-bool h
eqB-sound false false h = refl

-- ★ 两张 Fin n 上的布尔表逐格相等: 一条闭项（内核把全部 n 格求值之后比较）给出逐格相等
tabEq : ∀ (n : ℕ) (f g : Fin n → Bool) → allTrue? n (λ q → eqB (f q) (g q)) ≡ true → ∀ q → f q ≡ g q
tabEq n f g h q = eqB-sound (f q) (g q) (allTrue-sound n (λ q → eqB (f q) (g q)) h q)

--------------------------------------------------------------------------------
-- §2 与型表无关的搜索小件
--------------------------------------------------------------------------------

-- 决策值当显式参数的分支（零 with 的替代）: 是则用证明继续, 否则走另一支
withDec : ∀ {A B : Set} → Dec A → (A → B) → B → B
withDec (yes h) k _ = k h
withDec (no _) _ k = k

-- 有限扫描: 命中即返, 没命中把头的查询结果带给尾巴——单函数、结构递归
firstJust : ∀ {A B : Set} (xs : List A) (f : A → Maybe B) (r : Maybe B) → Maybe B
firstJust [] f r = r
firstJust (x ∷ xs) f (just y) = just y
firstJust (x ∷ xs) f nothing = firstJust xs f (f x)

bothJust : ∀ {A B : Set} → Maybe A → Maybe B → Maybe (A × B)
bothJust (just x) (just y) = just (x , y)
bothJust nothing _ = nothing
bothJust (just _) nothing = nothing

buildKids : (n : ℕ) (P : Fin (suc n) → Set) → (∀ q → Maybe (P q)) → Maybe (kids n P)
buildKids zero P run = run fzero
buildKids (suc n) P run =
  bothJust (run (fromℕ (suc n))) (buildKids n (λ q → P (inject₁ q)) (λ q → run (inject₁ q)))

parent-expand : ∀ (j f : ℕ) → suc j + suc (suc f) ≡ suc (suc (suc (j + f)))
parent-expand j f = trans (+-suc (suc j) (suc f)) (cong (λ n → suc (suc n)) (+-suc j f))

node-height : ∀ {j f L} → suc j + suc (suc f) ≡ L → suc (suc j) < L
node-height {j} {f} h =
  subst (λ n → suc (suc (suc j)) ≤ n) (trans (sym (parent-expand j f)) h)
    (s≤s (s≤s (s≤s (m≤m+n j f))))

fuel-step : ∀ {j f L} → suc j + suc (suc f) ≡ L → suc (suc j) + suc f ≡ L
fuel-step {j} {f} h = trans (sym (+-suc (suc j) (suc f))) h

-- upto 的 Maybe 版: 孩子表全齐才挂节点
bk-step : ∀ {N L d} {ω : Fin N → Fin d → Trit} {Y Z : Set} {T : Fin d → Y → Z → Trit}
         {j : ℕ} {p : BPath N j} {m : Fin N} →
         (hl : suc (suc j) < L) →
         Maybe (kids (toℕ m) (λ q → BT N L d ω Y Z T (suc (suc j)) ((p ▷ m) ▷ (emb m q)) (suc (toℕ (emb m q))))) →
         Maybe (BT N L d ω Y Z T (suc j) (p ▷ m) (suc (toℕ m)))
bk-step hl (just ks) = just (upto hl ks)
bk-step hl nothing = nothing

getTree : ∀ {A : Set} (m : Maybe A) → m ≢ nothing → A
getTree (just x) _ = x
getTree nothing h = ⊥-elim (h refl)

-- 读数: 节点、叶子、最深（叶子的深度 = 它的路径长度）
record Stats : Set where
  constructor ⟨_,_,_⟩
  field
    nodes : ℕ
    leaves : ℕ
    depth : ℕ

maxℕ : ℕ → ℕ → ℕ
maxℕ zero m = m
maxℕ (suc n) zero = suc n
maxℕ (suc n) (suc m) = suc (maxℕ n m)

--------------------------------------------------------------------------------
-- §3 参数化的构造器
--------------------------------------------------------------------------------

-- N′ + 1 条候选, 界 L = suc (suc L″)（根是节点, 所以 L ≥ 2）, 坐标维数 d。K 个型: 第 i 个型有 tyE i 行泛函 tyA i、Sel 表 tySel i（与 tyA i、ω 逐格对账 tySelOk）、
-- 界 tyHB i、假设 tyHyp i。搜索先试 0 号型, 依次往后, 第一个命中的型闭叶。
module Build (N′ L″ d : ℕ) (ω : Fin (suc N′) → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit)
             (K : ℕ) (tyE : Fin K → ℕ) (tyA : ∀ i → Fin (tyE i) → Fin d → Trit)
             (tySel : Fin K → Fin (suc N′) → Bool)
             (tySelOk : ∀ i q → tySel i q ≡ orth? (tyE i) d (tyA i) (ω q))
             (tyHB : Fin K → ℕ)
             (tyHyp : ∀ i {r} → RankLE (Fin (tyE i)) Y Z (λ c y z → sumFin (λ k → tyA i c k ⊗ T k y z)) r → tyHB i ≤ r) where

  N : ℕ
  N = suc N′

  L′ : ℕ
  L′ = suc L″

  L : ℕ
  L = suc L′

  -- 叶子的正交性义务: 由对账 tySelOk 与 §1 的 orth-sound 推出, 不是表
  --    tySelOk i q : tySel i q ≡ orth? …;  h : tySel i q ≡ true  ⟹  sym (tySelOk i q) 再接 h : orth? … ≡ true
  orth : ∀ i q → tySel i q ≡ true → ∀ c → sumFin (λ k → tyA i c k ⊗ ω q k) ≡ T₀
  orth i q h c =
    orth-sound (tyE i) d (tyA i) (ω q) c (trans (sym (tySelOk i q)) h)

  record Picks {j} (p : BPath N j) (sel : Fin N → Bool) (m : ℕ) : Set where
    constructor picks
    field
      pos : Fin m → Fin j
      pos-inj : ∀ q q′ → pos q ≡ pos q′ → q ≡ q′
      match : ∀ q → sel (path-nth p (pos q)) ≡ true

  -- 这格命中与否由参数 b 给出（调用方传 sel i 本身）: 计数与挑选一趟同时产出, 计数是 Σ 的第一分量
  picksStep : ∀ {j} (p : BPath N j) (sel : Fin N → Bool) (i : Fin N) (b : Bool) → sel i ≡ b →
              Σ ℕ (λ m → Picks p sel m) → Σ ℕ (λ m → Picks (p ▷ i) sel m)
  -- 这格不在表里: 计数不变, 格子整体下移一位
  picksStep p sel i false _ (k , pk) =
    k , picks (λ q → fsuc (Picks.pos pk q))
              (λ q q′ e → Picks.pos-inj pk q q′ (suc-injective e))
              (λ q → Picks.match pk q)
  -- 这格命中了: 计数加一, 新格排最前
  picksStep p sel i true e (k , pk) =
    suc k , picks (λ { fzero → fzero ; (fsuc q) → fsuc (Picks.pos pk q) })
                  (λ { fzero fzero _ → refl
                     ; fzero (fsuc q′) ()
                     ; (fsuc q) fzero ()
                     ; (fsuc q) (fsuc q′) e′ → cong fsuc (Picks.pos-inj pk q q′ (suc-injective e′)) })
                  (λ { fzero → e ; (fsuc q) → Picks.match pk q })

  picksOf : ∀ {j} (p : BPath N j) (sel : Fin N → Bool) → Σ ℕ (λ m → Picks p sel m)
  picksOf ε sel = zero , picks (λ ()) (λ ()) (λ ())
  picksOf (p ▷ i) sel = picksStep p sel i (sel i) refl (picksOf p sel)

  leafOf : ∀ {j} (p : BPath N (suc j)) (b : ℕ) (i : Fin K) →
           L ≤ proj₁ (picksOf p (tySel i)) + tyHB i →
           BT N L d ω Y Z T (suc j) p b
  leafOf p b i h =
    leaf′ (tyA i) (Picks.pos pk) (Picks.pos-inj pk) (λ q → path-nth p (Picks.pos pk q)) (λ q → refl)
      (λ c q → orth i (path-nth p (Picks.pos pk q)) (Picks.match pk q) c)
      (tyHB i) (tyHyp i) h
    where
    pk = proj₂ (picksOf p (tySel i))

  tryType : ∀ {j} (p : BPath N (suc j)) (b : ℕ) (i : Fin K) → Maybe (BT N L d ω Y Z T (suc j) p b)
  tryType p b i =
    withDec (L ≤? proj₁ (picksOf p (tySel i)) + tyHB i)
      (λ h → just (leafOf p b i h)) nothing

  findLeaf : ∀ {j} (p : BPath N (suc j)) (b : ℕ) → Maybe (BT N L d ω Y Z T (suc j) p b)
  findLeaf p b = firstJust (allFin K) (tryType p b) nothing

  childBT : ∀ {j} (p : BPath N j) (i : Fin N) → Fin (suc (toℕ i)) → Set
  childBT {j = j} p i q = BT N L d ω Y Z T (suc j) (p ▷ (emb i q)) (suc (toℕ (emb i q)))

  -- 按燃料递归: 燃料不变式 suc j + fuel ≡ L（fuel = L′ − j, 根的孩子 fuel = L′）。叶子命中直接过; 没命中才展开孩子表
  buildChild : ∀ {j} (fuel : ℕ) (p : BPath N j) (i : Fin N) →
               suc j + fuel ≡ L →
               Maybe (BT N L d ω Y Z T (suc j) (p ▷ i) (suc (toℕ i))) →
               Maybe (BT N L d ω Y Z T (suc j) (p ▷ i) (suc (toℕ i)))
  buildChild zero p i h lf = lf
  buildChild (suc zero) p i h lf = lf
  buildChild (suc (suc f)) p i h (just t) = just t
  buildChild (suc (suc f)) p i h nothing =
    bk-step (node-height h)
            (buildKids (toℕ i) (childBT (p ▷ i) i)
                       (λ q → buildChild (suc f) (p ▷ i) (emb i q) (fuel-step h)
                                         (findLeaf ((p ▷ i) ▷ (emb i q)) (suc (toℕ (emb i q))))))

  rootP : Fin N → Set
  rootP i = BT N L d ω Y Z T (suc zero) (ε ▷ i) (suc (toℕ i))

  rootKids : Maybe (kids N′ rootP)
  rootKids = buildKids N′ rootP (λ i → buildChild L′ ε i refl (findLeaf (ε ▷ i) (suc (toℕ i))))

  rootBuild-step : Maybe (kids N′ rootP) → Maybe (BT N L d ω Y Z T zero ε N)
  rootBuild-step (just ks) = just (node (s≤s (s≤s z≤n)) (λ i h → kids-tab N′ rootP ks i))
  rootBuild-step nothing = nothing

  rootBuild : Maybe (BT N L d ω Y Z T zero ε N)
  rootBuild = rootBuild-step rootKids

  -- ★ 树上的张量至少 L 项（M49 的 bt-sound; 候选集要被 cov 覆盖）。直接吃树, 不在这里引用 rootBuild。
  boundOf : BT N L d ω Y Z T zero ε N →
            (∀ (a : Fin d → Trit) → Σ (Fin d) (λ k → a k ≢ T₀) →
             Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → a k ≡ (μ ⊗ ω i k)))) →
            ∀ r → RankLE (Fin d) Y Z T r → L ≤ r
  boundOf t cov r ρ = bt-sound ω Y Z T fzero cov t r ρ

  -- 读数: 对所有下标 < b 的孩子求和（节点自己算一个节点, 叶子算一片叶子, 深度取最大）
  zeroStats : Stats
  zeroStats = ⟨ zero , zero , zero ⟩

  addStats : Stats → Stats → Stats
  addStats ⟨ a , b , c ⟩ ⟨ a′ , b′ , c′ ⟩ = ⟨ a + a′ , b + b′ , maxℕ c c′ ⟩

  nodeStats : Stats → Stats
  nodeStats ⟨ a , b , c ⟩ = ⟨ suc a , b , c ⟩

  sumStats : (n : ℕ) → (f : ∀ i → (toℕ i < n) → Stats) → List (Fin N) → Stats → Stats
  sumStats n f [] acc = acc
  sumStats n f (i ∷ is) acc =
    withDec (toℕ i <? n) (λ h → sumStats n f is (addStats acc (f i h))) (sumStats n f is acc)

  statsFrom : ∀ {j p b} → BT N L d ω Y Z T j p b → ℕ → Stats
  statsFrom (leaf e m A M mi o hb hyp h) c = ⟨ zero , suc zero , c ⟩
  statsFrom {b = b} (node hl child) c =
    nodeStats (sumStats b (λ i h → statsFrom (child i h) (suc c)) (allFin N) zeroStats)

  statsOf : ∀ {j p b} → BT N L d ω Y Z T j p b → Stats
  statsOf t = statsFrom t zero
