{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckState27 —— 27 状态正式模块族的独立检查件
--
-- 检查对象（均为正式模块，不再在检查件内重复定义）：
--   · Sovereign.Logic.State27
--   · Sovereign.Logic.Decidable27
--   · Sovereign.Logic.Transition27
--   · Sovereign.Logic.TransTable27
--   · Sovereign.Logic.Output27
--   · Sovereign.Logic.BridgeTensor27
--   · Sovereign.Logic.BridgeT6State27
--   以及 Output27Count / StructureConstants27 / TransTableCount27 / SO2F3 / Relation27 /
--   Rel27Count / DetP27 / OrbitCount27 / Reach27 / MatrixEnum27（见下方 import）。
--
-- 本文件只做检查，不新增 postulate / hole / REWRITE 规则。
module CheckState27 where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; *-suc)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; length; filter)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable using (isYes)
open import Data.List.Membership.Propositional using (_∈_)
open import Sovereign.Algebra.FieldTower.Intercept using (_==²⁷_)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SigmaRankGF3 using (Σℕ; matP)
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (rankF; rk)

open import Sovereign.Logic.State27
  using (State27; lin27; st27-code; st27-decode;
         st27-decode-code; st27-code-decode; st27-lin27-toℕ;
         decEqState27; st27-toGF; gfTo-st27;
         st27-toGF-gfTo; gfTo-st27-toGF;
         st27-toVec; vecTo-st27; st27-toVec-vecTo; vecTo-st27-toVec)
open import Sovereign.Logic.Decidable27
  using (allStates27; allStates27-length; allStates27-complete;
         allStates27-unique; dedup-allStates27-length;
         lookupAt27; lookupAt27-tab; lookup-dec-consistent; allStates27-sound)
open import Sovereign.Logic.Transition27
  using (id27; frob27; frob27-toGF; frob27³; stepAt27; stepAt27-vec;
         stepAt27³; stepAt27-differs; Trans27; decTrans27;
         frob27-fixed-count; frob27-nonfixed-count;
         frob27-fixed-0; frob27-fixed-1; frob27-fixed-2;
         Cycle27; frob27-cycle1; frob27-cycle2; frob27-cycle3;
         frob27-cycle4; frob27-cycle5; frob27-cycle6;
         frob27-cycle7; frob27-cycle8)
open import Sovereign.Logic.TransTable27
  using (transTable27; transTable27-lookup-eq-chk;
         isYes-true-rel; isYes-false-nrel;
         flippedTransTable27; flipped-table-correctness-fails;
         flipped-table-not-relation)
open import Sovereign.Logic.Output27
  using (Output27; constOutput27; proj1Output27; proj2Output27; proj3Output27;
         zeroOutput27; oneOutput27; proj1Output27-value;
         proj2Output27-value; proj3Output27-value;
         output-deterministic;
         outputAll; outputAll-length; output-eval-length;
         decOutputsAgree; zeroOutput27≢oneOutput27)
open import Sovereign.Logic.BridgeTensor27
  using (tensorIdx27; stateToTensorIdx27; tensorIdx27-round;
         stateToTensorIdx27-round; tensor-Σ-rank-budget;
         tensor-Σ-rk≤3r; tensor-Σ-between-3r)
open import Sovereign.Logic.BridgeT6State27
  using (t6Vec6-to-pair27; pair27-to-t6Vec6;
         t6Vec6-pair27-round; pair27-t6Vec6-round)
open import Sovereign.Logic.Output27Count
  using (outputToFin; finToOutput; output-fin-round; fin-output-round)
open import Sovereign.Logic.StructureConstants27
  using (mm-support; mm-support-27)
open import Sovereign.Logic.TransTableCount27
  using (table-true-count; table-true-count-126)
open import Sovereign.Logic.SO2F3
  using (SO2; IsSO2; SO2-is-C4; SO2→AlphaPower; rot→SO2;
         AlphaPower→SO2-round)
open import Sovereign.Logic.Relation27
  using (Rel27; rel27-lookup; Rel27-holds; decRel27;
         transTable27-Rel; transTable27-holds→Trans27;
         rel27-from-pred; rel27-from-pred-lookup;
         rel27-to-pred; rel27-from-to; rel27-to-from;
         rel27-complement; rel27-union; rel27-intersect;
         rel27-zero; rel27-full; rel27-zero-not; rel27-full-holds; rel27-false≢true;
         rel27-complement-true; rel27-true-count; rel27-cell-count;
         rel27-zero-count; rel27-full-count;
         rel27-id; rel27-id-holds→; rel27-id-holds←;
         rel27-compose; rel27-compose-holds→; rel27-compose-holds←;
         rel27-all; rel27-exists; rel27-reflexive; rel27-symmetric;
         rel27-compose-id; rel27-compose-idˡ→; rel27-compose-idˡ←;
         rel27-compose-idʳ→; rel27-compose-idʳ←)
open import Sovereign.Logic.Rel27Count
  using (rel27ToRows; rowsToRel27; rel27-rows-round; rows-rel27-round;
         rel27ToFin; finToRel27; rel27-fin-round; fin-rel27-round;
         rel27-card-exponent)
open import Sovereign.Logic.Reach27
  using (Reach27; trans27→reach27; reach27-all)
open import Sovereign.Logic.MatrixEnum27
  using (invCount; invCount-11232; invCount≡GL3; planeRepCount; planeRepCount-576;
         invCount·planeRepCount)
open import Sovereign.Logic.PlaneEig27
  using (eigAgree; allInv-IN≡noEig; eigRepCount; eigRepCount-576;
         eigRepCount≡planeRepCount)
open import Sovereign.Logic.Rel27Algebra
  using (rel27-ext; rel27-converse; rel27-converse²; rel27-converse-union;
         rel27-converse-intersect; rel27-converse-compose; rel27-converse-id;
         rel27-union-comm; rel27-union-assoc; rel27-intersect-comm; rel27-intersect-assoc;
         rel27-union-absorb; rel27-intersect-absorb;
         rel27-intersect-distribˡ; rel27-intersect-distribʳ;
         rel27-union-distribˡ; rel27-union-distribʳ;
         rel27-union-identityˡ; rel27-union-identityʳ;
         rel27-intersect-identityˡ; rel27-intersect-identityʳ;
         rel27-union-zeroˡ; rel27-union-zeroʳ;
         rel27-intersect-zeroˡ; rel27-intersect-zeroʳ;
         rel27-union-complement; rel27-intersect-complement; rel27-complement-involutive;
         rel27-complement-union; rel27-complement-intersect;
         rel27-compose-assoc; rel27-compose-distrˡ; rel27-compose-distrʳ;
         rel27-compose-unitˡ; rel27-compose-unitʳ;
         rel27-compose-zeroˡ; rel27-compose-zeroʳ)
open import Sovereign.Algebra.Jacobian.CRTDet using (detT)
open import Sovereign.Base.Trit using (T₁; T₂)
open import Sovereign.Logic.DetP27
  using (P27; detT-P27; detT-P27±1)
open import Sovereign.Logic.OrbitCount27
  using (noEigCount; noEigCount-3456; GL3; GL3-11232;
         totalPlanes; totalPlanes-8069620; badPlanes; badPlanes-808704; badPlanes-cross)

--------------------------------------------------------------------------------
-- 1. 载体、编码与全枚举读数
--------------------------------------------------------------------------------

chk-state-cod : ∀ s → st27-decode (st27-code s) ≡ s
chk-state-cod s = st27-decode-code s

chk-state-decode : ∀ k → st27-code (st27-decode k) ≡ k
chk-state-decode k = st27-code-decode k

chk-all-states-length : length allStates27 ≡ 27
chk-all-states-length = allStates27-length

chk-all-states-complete : ∀ s → s ∈ allStates27
chk-all-states-complete s = allStates27-complete s

chk-decoupled-output : length (outputAll zeroOutput27) ≡ 27
chk-decoupled-output = output-eval-length

--------------------------------------------------------------------------------
-- 2. 转移读数与循环见证
--------------------------------------------------------------------------------

chk-frob-cycle1 : Cycle27
chk-frob-cycle1 = frob27-cycle1

chk-frob-cycle8 : Cycle27
chk-frob-cycle8 = frob27-cycle8

chk-step-differs : ∀ j s → stepAt27 j s ≢ s
chk-step-differs = stepAt27-differs

chk-frob³ : ∀ s → frob27 (frob27 (frob27 s)) ≡ s
chk-frob³ = frob27³

chk-step³ : ∀ j s → stepAt27 j (stepAt27 j (stepAt27 j s)) ≡ s
chk-step³ = stepAt27³

--------------------------------------------------------------------------------
-- 3. 判定表与负控制
--------------------------------------------------------------------------------

chk-table-cell : ∀ i j → lookupAt27 transTable27 (st27-decode i) (st27-decode j)
  ≡ isYes (decTrans27 (st27-decode i) (st27-decode j))
chk-table-cell i j =
  trans (cong (λ x → lookup (lookup transTable27 x) (st27-code (st27-decode j)))
              (st27-code-decode i))
    (trans (cong (λ y → lookup (lookup transTable27 i) y) (st27-code-decode j))
           (transTable27-lookup-eq-chk i j))

chk-flipped-cell : lookupAt27 flippedTransTable27 (st27-decode fzero) (st27-decode fzero) ≡ false
chk-flipped-cell = flipped-table-correctness-fails

chk-flipped-not-rel : lookupAt27 flippedTransTable27 (st27-decode fzero) (st27-decode fzero) ≡ true → ⊥
chk-flipped-not-rel = flipped-table-not-relation

--------------------------------------------------------------------------------
-- 4. 张量桥与 T6 桥
--------------------------------------------------------------------------------

chk-tensor-round : ∀ x → stateToTensorIdx27 (tensorIdx27 x) ≡ x
chk-tensor-round = tensorIdx27-round

chk-tensor-Σ-between : ∀ r (ρ : RankLE
  (Pos 3)
  (Pos 3)
  (Out 3)
  (mm 3) r) →
  (27 ≤ Σℕ
    (λ t → rk
      (rankF
        (matP
          (RankLE.ra ρ) t)))) ×
  (Σℕ
    (λ t → rk
      (rankF
        (matP
          (RankLE.ra ρ) t))) ≤ 3 * r)
chk-tensor-Σ-between r ρ = tensor-Σ-between-3r ρ

chk-t6-round : ∀ v → pair27-to-t6Vec6 (t6Vec6-to-pair27 v) ≡ v
chk-t6-round = t6Vec6-pair27-round

chk-t6-round′ : ∀ p → t6Vec6-to-pair27 (pair27-to-t6Vec6 p) ≡ p
chk-t6-round′ = pair27-t6Vec6-round

--------------------------------------------------------------------------------
-- 5. 输出函数可判定性与负控制
--------------------------------------------------------------------------------

chk-output-dec-pos : ∀ s → zeroOutput27 s ≡ zeroOutput27 s
chk-output-dec-pos s with decOutputsAgree zeroOutput27 zeroOutput27
... | yes p = p s
... | no ¬p = ⊥-elim (¬p (λ _ → refl))

chk-output-dec-neg : ∀ (q : ∀ s → zeroOutput27 s ≡ oneOutput27 s) → ⊥
chk-output-dec-neg q with decOutputsAgree zeroOutput27 oneOutput27
... | yes p = zeroOutput27≢oneOutput27 p
... | no ¬p = ¬p q

chk-output-deterministic : ∀ {s t : State27} → s ≡ t → proj1Output27 s ≡ proj1Output27 t
chk-output-deterministic = output-deterministic proj1Output27

--------------------------------------------------------------------------------
-- 6. 计数、结构常数、SO(2,F₃) 与一般关系桥
--------------------------------------------------------------------------------

chk-output-count-round : ∀ k → outputToFin (finToOutput k) ≡ k
chk-output-count-round = output-fin-round

chk-output-count-round′ : ∀ g s → finToOutput (outputToFin g) s ≡ g s
chk-output-count-round′ = fin-output-round

chk-mm-support : mm-support ≡ 27
chk-mm-support = mm-support-27

chk-table-true-count : table-true-count ≡ 126
chk-table-true-count = table-true-count-126

chk-so2-round : ∀ a → SO2→AlphaPower (rot→SO2 a) ≡ a
chk-so2-round = AlphaPower→SO2-round

chk-rel27-dec : ∀ R s t → Dec (Rel27-holds R s t)
chk-rel27-dec = decRel27

chk-rel27-transbridge : ∀ s t → Rel27-holds transTable27-Rel s t → Trans27 s t
chk-rel27-transbridge = transTable27-holds→Trans27

chk-rel27-cell-count : 27 * 27 ≡ 729
chk-rel27-cell-count = rel27-cell-count

chk-rel27-full-count : rel27-true-count rel27-full ≡ 729
chk-rel27-full-count = rel27-full-count

chk-rel27-zero-count : rel27-true-count rel27-zero ≡ 0
chk-rel27-zero-count = rel27-zero-count

chk-rel27-full : ∀ s t → Rel27-holds rel27-full s t
chk-rel27-full = rel27-full-holds

chk-rel27-from-to : ∀ R → rel27-from-pred (λ s t → rel27-lookup R s t) ≡ R
chk-rel27-from-to = rel27-from-to

chk-rel27-to-from : ∀ (f : State27 → State27 → Bool) s t →
  rel27-to-pred (rel27-from-pred f) s t ≡ f s t
chk-rel27-to-from = rel27-to-from

chk-rel27-rows-round : ∀ R → rowsToRel27 (rel27ToRows R) ≡ R
chk-rel27-rows-round = rows-rel27-round

chk-rel27-fin-round : ∀ R → finToRel27 (rel27ToFin R) ≡ R
chk-rel27-fin-round = rel27-fin-round

chk-rel27-lunit : ∀ R s t → Rel27-holds R s t → Rel27-holds (rel27-compose rel27-id R) s t
chk-rel27-lunit = rel27-compose-idˡ←

chk-rel27-runit : ∀ R s t → Rel27-holds R s t → Rel27-holds (rel27-compose R rel27-id) s t
chk-rel27-runit = rel27-compose-idʳ←

chk-detp27 : detT P27 ≡ T₂
chk-detp27 = detT-P27

chk-detp27-pm1 : detT P27 ≡ T₁ ⊎ detT P27 ≡ T₂
chk-detp27-pm1 = detT-P27±1

chk-orbit-noeig : noEigCount ≡ 3456
chk-orbit-noeig = noEigCount-3456

chk-orbit-planes : badPlanes ≡ 808704
chk-orbit-planes = badPlanes-808704

chk-orbit-cross : GL3 * 3456 ≡ 48 * 808704
chk-orbit-cross = badPlanes-cross

chk-orbit-totalplanes : totalPlanes ≡ 8069620
chk-orbit-totalplanes = totalPlanes-8069620

--------------------------------------------------------------------------------
-- 7. 单轨性（2026-12-15 续）：27 状态机在自身转移下恰是一条轨道
--------------------------------------------------------------------------------

chk-reach-trans : ∀ {s t} → Trans27 s t → Reach27 s t
chk-reach-trans = trans27→reach27

chk-reach-all : ∀ s t → Reach27 s t
chk-reach-all = reach27-all

-- 负控制（证明形式的，不是「编译失败」）：只用 {恒等, Frobenius} 时原点哪里也去不了。
-- 原点是 Frobenius 的不动点，而可达关系保持「等于原点」这一性质；
-- 所以 reach27-all 里三个坐标步进缺一不可，这条定理不是空转。
data ReachF27 : State27 → State27 → Set where
  rf-id   : ∀ s → ReachF27 s s
  rf-frob : ∀ s → ReachF27 s (frob27 s)
  rf-seq  : ∀ {s t u} → ReachF27 s t → ReachF27 t u → ReachF27 s u

reachF27-pres :
  (P : State27 → Set) → (∀ s → P s → P (frob27 s)) →
  ∀ {s t} → ReachF27 s t → P s → P t
reachF27-pres P hf (rf-id s)    ps = ps
reachF27-pres P hf (rf-frob s)  ps = hf s ps
reachF27-pres P hf (rf-seq p q) ps =
  reachF27-pres P hf q (reachF27-pres P hf p ps)

frob27-origin-fixed : frob27 (fzero , fzero , fzero) ≡ (fzero , fzero , fzero)
frob27-origin-fixed = refl

-- 单独给 0 ∈ Fin 3 起名：直接写 fsuc fzero ≢ fzero 会留下隐参数 n 的未解元变量，
-- 而本机 Agda 不接受把类型标注 (fzero : Fin 3) 直接作中缀运算符的操作数（2026-12-15 探针实测）。
chk-zero27 : Fin 3
chk-zero27 = fzero

fsuc27≢fzero : fsuc fzero ≡ chk-zero27 → ⊥
fsuc27≢fzero ()

chk-reach-neg : ReachF27 (fzero , fzero , fzero) (fsuc fzero , fzero , fzero) → ⊥
chk-reach-neg p =
  fsuc27≢fzero
    (cong proj₁ (reachF27-pres (λ t → t ≡ (fzero , fzero , fzero)) hf p refl))
  where
  hf : ∀ s → s ≡ (fzero , fzero , fzero) →
       frob27 s ≡ (fzero , fzero , fzero)
  hf s e = trans (cong frob27 e) frob27-origin-fixed

--------------------------------------------------------------------------------
-- 8. 枚举计数（2026-12-15 续）：可逆矩阵 11232、过 I 的全可逆平面规范代表元 576
--------------------------------------------------------------------------------

-- 枚举计数（3⁹ 个矩阵逐个求和后由内核归约），不是闭式。
chk-inv-count : invCount ≡ 11232
chk-inv-count = invCount-11232

-- 闭式 GL3 = (3³−1)(3³−3)(3³−9) 与枚举计数相同。
chk-inv-count-GL3 : invCount ≡ GL3
chk-inv-count-GL3 = invCount≡GL3

-- 枚举计数（N₁₁ = 0 的 3⁸ 个矩阵逐个求和后由内核归约）。
chk-plane-reps : planeRepCount ≡ 576
chk-plane-reps = planeRepCount-576

-- 算术恒等式；**不是**「全可逆平面共 808,704 个」的计数定理（双重计数那一步未进内核，
-- 见 MatrixEnum27 头注的诚实边界）。
chk-inv-times-reps : invCount * planeRepCount ≡ 8 * 808704
chk-inv-times-reps = invCount·planeRepCount

--------------------------------------------------------------------------------
-- 9. 全可逆 ⟺ 无特征值（2026-12-15 续）：Logic.PlaneEig27
--------------------------------------------------------------------------------

-- span{I,N} 的 8 个非零元全可逆 ⟺ N 没有 F₃ 特征值（N₁₁ = 0）。
-- 内核对 3⁸ = 6,561 个 N 逐个判定；负控制 neg/NegEigWrongN11.agda 把 N₁₁ 错写成 1，被内核报否。
chk-plane-eig : ∀ q r s t u v w x → eigAgree q r s t u v w x
chk-plane-eig = allInv-IN≡noEig

-- 第二个枚举计数（规范代表元 ∧ 无特征值）：与 planeRepCount 判据不同、数值相同。
chk-eig-rep-count : eigRepCount ≡ 576
chk-eig-rep-count = eigRepCount-576

-- 两个计数逐层相等（由 chk-plane-eig 经 sumℕ-cong 搬运）。
chk-eig-rep≡plane : eigRepCount ≡ planeRepCount
chk-eig-rep≡plane = eigRepCount≡planeRepCount

--------------------------------------------------------------------------------
-- 10. 关系代数律（2026-12-15 续）：Logic.Rel27Algebra
--     都是**表层面**的等式（Vec (Vec Bool 27) 27 相等），不只是「成立层面」的等价。
--------------------------------------------------------------------------------

-- 外延性：逐点 lookup 相等 ⇒ 表相等（其余各律都经它化成逐点 Bool 等式）。
chk-rel27-ext : ∀ R S → (∀ s t → rel27-lookup R s t ≡ rel27-lookup S s t) → R ≡ S
chk-rel27-ext = rel27-ext

-- 布尔代数律：交换、结合、吸收
chk-rel27-union-comm : ∀ R S → rel27-union R S ≡ rel27-union S R
chk-rel27-union-comm = rel27-union-comm

chk-rel27-intersect-comm : ∀ R S → rel27-intersect R S ≡ rel27-intersect S R
chk-rel27-intersect-comm = rel27-intersect-comm

chk-rel27-union-assoc : ∀ R S T →
  rel27-union (rel27-union R S) T ≡ rel27-union R (rel27-union S T)
chk-rel27-union-assoc = rel27-union-assoc

chk-rel27-intersect-assoc : ∀ R S T →
  rel27-intersect (rel27-intersect R S) T ≡ rel27-intersect R (rel27-intersect S T)
chk-rel27-intersect-assoc = rel27-intersect-assoc

chk-rel27-union-absorb : ∀ R S → rel27-union R (rel27-intersect R S) ≡ R
chk-rel27-union-absorb = rel27-union-absorb

chk-rel27-intersect-absorb : ∀ R S → rel27-intersect R (rel27-union R S) ≡ R
chk-rel27-intersect-absorb = rel27-intersect-absorb

-- 分配律（四条）
chk-rel27-intersect-distribˡ : ∀ R S T →
  rel27-intersect R (rel27-union S T) ≡
  rel27-union (rel27-intersect R S) (rel27-intersect R T)
chk-rel27-intersect-distribˡ = rel27-intersect-distribˡ

chk-rel27-intersect-distribʳ : ∀ R S T →
  rel27-intersect (rel27-union R S) T ≡
  rel27-union (rel27-intersect R T) (rel27-intersect S T)
chk-rel27-intersect-distribʳ = rel27-intersect-distribʳ

chk-rel27-union-distribˡ : ∀ R S T →
  rel27-union R (rel27-intersect S T) ≡
  rel27-intersect (rel27-union R S) (rel27-union R T)
chk-rel27-union-distribˡ = rel27-union-distribˡ

chk-rel27-union-distribʳ : ∀ R S T →
  rel27-union (rel27-intersect R S) T ≡
  rel27-intersect (rel27-union R T) (rel27-union S T)
chk-rel27-union-distribʳ = rel27-union-distribʳ

-- 单位元与零元
chk-rel27-union-identityˡ : ∀ R → rel27-union rel27-zero R ≡ R
chk-rel27-union-identityˡ = rel27-union-identityˡ

chk-rel27-union-identityʳ : ∀ R → rel27-union R rel27-zero ≡ R
chk-rel27-union-identityʳ = rel27-union-identityʳ

chk-rel27-intersect-identityˡ : ∀ R → rel27-intersect rel27-full R ≡ R
chk-rel27-intersect-identityˡ = rel27-intersect-identityˡ

chk-rel27-intersect-identityʳ : ∀ R → rel27-intersect R rel27-full ≡ R
chk-rel27-intersect-identityʳ = rel27-intersect-identityʳ

chk-rel27-union-zeroˡ : ∀ R → rel27-union rel27-full R ≡ rel27-full
chk-rel27-union-zeroˡ = rel27-union-zeroˡ

chk-rel27-union-zeroʳ : ∀ R → rel27-union R rel27-full ≡ rel27-full
chk-rel27-union-zeroʳ = rel27-union-zeroʳ

chk-rel27-intersect-zeroˡ : ∀ R → rel27-intersect rel27-zero R ≡ rel27-zero
chk-rel27-intersect-zeroˡ = rel27-intersect-zeroˡ

chk-rel27-intersect-zeroʳ : ∀ R → rel27-intersect R rel27-zero ≡ rel27-zero
chk-rel27-intersect-zeroʳ = rel27-intersect-zeroʳ

-- 补
chk-rel27-union-complement : ∀ R → rel27-union R (rel27-complement R) ≡ rel27-full
chk-rel27-union-complement = rel27-union-complement

chk-rel27-intersect-complement : ∀ R → rel27-intersect R (rel27-complement R) ≡ rel27-zero
chk-rel27-intersect-complement = rel27-intersect-complement

chk-rel27-complement-involutive : ∀ R → rel27-complement (rel27-complement R) ≡ R
chk-rel27-complement-involutive = rel27-complement-involutive

chk-rel27-complement-union : ∀ R S →
  rel27-complement (rel27-union R S) ≡
  rel27-intersect (rel27-complement R) (rel27-complement S)
chk-rel27-complement-union = rel27-complement-union

chk-rel27-complement-intersect : ∀ R S →
  rel27-complement (rel27-intersect R S) ≡
  rel27-union (rel27-complement R) (rel27-complement S)
chk-rel27-complement-intersect = rel27-complement-intersect

-- 复合：结合律、对并的左 / 右分配律、单位元、零元
chk-rel27-compose-assoc : ∀ R S T →
  rel27-compose (rel27-compose R S) T ≡ rel27-compose R (rel27-compose S T)
chk-rel27-compose-assoc = rel27-compose-assoc

chk-rel27-compose-distrˡ : ∀ R S T →
  rel27-compose (rel27-union R S) T ≡
  rel27-union (rel27-compose R T) (rel27-compose S T)
chk-rel27-compose-distrˡ = rel27-compose-distrˡ

chk-rel27-compose-distrʳ : ∀ R S T →
  rel27-compose R (rel27-union S T) ≡
  rel27-union (rel27-compose R S) (rel27-compose R T)
chk-rel27-compose-distrʳ = rel27-compose-distrʳ

chk-rel27-compose-unitˡ : ∀ R → rel27-compose rel27-id R ≡ R
chk-rel27-compose-unitˡ = rel27-compose-unitˡ

chk-rel27-compose-unitʳ : ∀ R → rel27-compose R rel27-id ≡ R
chk-rel27-compose-unitʳ = rel27-compose-unitʳ

chk-rel27-compose-zeroˡ : ∀ R → rel27-compose rel27-zero R ≡ rel27-zero
chk-rel27-compose-zeroˡ = rel27-compose-zeroˡ

chk-rel27-compose-zeroʳ : ∀ R → rel27-compose R rel27-zero ≡ rel27-zero
chk-rel27-compose-zeroʳ = rel27-compose-zeroʳ

-- 逆关系
chk-rel27-converse² : ∀ R → rel27-converse (rel27-converse R) ≡ R
chk-rel27-converse² = rel27-converse²

chk-rel27-converse-union : ∀ R S →
  rel27-converse (rel27-union R S) ≡
  rel27-union (rel27-converse R) (rel27-converse S)
chk-rel27-converse-union = rel27-converse-union

chk-rel27-converse-intersect : ∀ R S →
  rel27-converse (rel27-intersect R S) ≡
  rel27-intersect (rel27-converse R) (rel27-converse S)
chk-rel27-converse-intersect = rel27-converse-intersect

chk-rel27-converse-compose : ∀ R S →
  rel27-converse (rel27-compose R S) ≡
  rel27-compose (rel27-converse S) (rel27-converse R)
chk-rel27-converse-compose = rel27-converse-compose

chk-rel27-converse-id : rel27-converse rel27-id ≡ rel27-id
chk-rel27-converse-id = rel27-converse-id

-- 两张具体表（内核算得动）：下标 1 的坐标步进、Frobenius。
one₃ : Fin 3
one₃ = fsuc fzero

step2-table : Rel27
step2-table = rel27-from-pred (λ s t → isYes (decEqState27 (stepAt27 one₃ s) t))

frob-table : Rel27
frob-table = rel27-from-pred (λ s t → isYes (decEqState27 (frob27 s) t))

chk-origin27 : State27
chk-origin27 = fzero , fzero , fzero

chk-e2-27 : State27
chk-e2-27 = fzero , fsuc fzero , fzero

-- 反序律在这两张具体表上由内核整表算出（单独探针里比只加载依赖多约 17 秒，单次读数；
-- 全量门禁的总时间波动大于这个增量，不能拿门禁总时间来估这一条的开销）。
chk-rel27-conv-compose-computed :
  rel27-converse (rel27-compose step2-table frob-table) ≡
  rel27-compose (rel27-converse frob-table) (rel27-converse step2-table)
chk-rel27-conv-compose-computed = refl

-- 负控制（证明形式的）：复合不可交换。(原点, e₂) 这一格上，
-- 「先步进后 Frobenius」是 false，「先 Frobenius 后步进」是 true（内核归约读出）。
-- 负控制文件 neg/NegAlgebraOrder.agda 把反序律的次序写反，被内核报否。
chk-rel27-compose-noncomm :
  rel27-compose step2-table frob-table ≡ rel27-compose frob-table step2-table → ⊥
chk-rel27-compose-noncomm e =
  rel27-false≢true (cong (λ T → rel27-lookup T chk-origin27 chk-e2-27) e)
