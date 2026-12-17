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
--   Rel27Count / DetP27 / OrbitCount27 / Reach27 / MatrixEnum27，以及 Group81 / F27Copies（见下方 import）。
--
-- 本文件只做检查，不新增 postulate / hole / REWRITE 规则。
module CheckState27 where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; *-suc)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; length; filter; allFin)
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
         invCount·planeRepCount; goodRep; firstNonZero)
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
open import Sovereign.Logic.Orbit11
  using (Orbit11; members; all-members; inMembers; classify27; orbit11-size; orbit-rep;
         classify27-correct; classify27-unique; orbit11-disjoint; members-closed;
         state27-once; orbit11-length; all-members-length; orbit11-count; classify27-rep;
         members-generated)
open import Sovereign.Logic.TransInv27
  using (origin27; add27; neg27;
         add27-comm; add27-assoc; add27-identityˡ; add27-identityʳ;
         add27-inverseˡ; add27-inverseʳ;
         sub27-shift; TransInv27; diffRel27; relDiff27;
         diffRel27-invariant; trans-inv-classify; relDiff27-diffRel27;
         stateFunToFin; finToStateFun; fin-stateFun-round; stateFun-fin-round)
open import Sovereign.Logic.FrobInv27
  using (frob27-origin27; frob27-add; frob27-neg; frob27-sub;
         FrobInv27; frobInv-diff→; frobInv-diff←;
         orbit-constant; orbit-const;
         orbitFun→diff; diff→orbitFun; orbitFun-round; diff-round;
         relDiff27-frob-inv; trans-frob-inv-classify;
         orbitFunToFin; finToOrbitFun; fin-orbitFun-round; orbitFun-fin-round)
open import Sovereign.Logic.Reflection27
  using (neg27²; neg27-fixed-unique; neg27-fixed-list; neg27-nonfixed-list; neg27-lower-list;
         neg27-rep-list; neg27-fixed-count; neg27-nonfixed-count; neg27-pair-count; neg27-orbit-count;
         neg27-trich; neg27-lower-swap; neg27-frob; neg27-step)
open import Sovereign.Algebra.GroupTheory.BurnsideMain using (numOrbitsOf)
open import Sovereign.Synthesis.Representation.Fin3Semiring using (neg3)
open import Sovereign.Synthesis.Representation.SL23Cayley using (add3)
open import Sovereign.Logic.Group81
  using (G81; A81; A81²; act81; mkP; _⊙81_; ε81; inv81;
         ⊙81-assoc; ⊙81-identityˡ; ⊙81-identityʳ; ⊙81-inverseˡ; ⊙81-inverseʳ;
         act81-ε; act81-⊙; orbit81-all; numOrbits-of-states; numOrbits-of-cells;
         frobPow; frobPow-comp; add3-invˡ; unit27; step27-add)
open import Sovereign.Logic.F27Copies
  using (copies; copies-144; ok-gen-all; OkP;
         N²₃-square; N₃-cube; F27-closed; F27-comm; F27-inv;
         F27-nonscalar-noEig; F27-scalar-eig; N₃-no-eig; span-distinct?; span-par)
open import Sovereign.Logic.F27Span
  using (span-par-read; in-span?→InSpan; InSpan→in-span?;
         F27-closedᵖ; F27-commᵖ; F27-invᵖ; tr₃-N₃∉)
open import Sovereign.Logic.F27Gen
  using (GenP; gen-all; N-in-S-rep; N²-in-S-rep; R²-in-S-N; nonscalar-no-eig; scalar-eig-all)
open import Sovereign.Logic.F27SpanEq
  using (span-par-nest; InSpan-nest; sep-sound; S⊆rep; rep⊆S; span-inj; span-injᵇ)
open import Sovereign.Logic.F27MulLin
  using (mm₃-cong; mm₃-scaleˡ; mm₃-scaleʳ; mm₃-addˡ; mm₃-addʳ; mm₃-sumˡ; mm₃-sumʳ; mm₃-lin)
open import Sovereign.Logic.F27Reps
  using (reps-144; reps-complete; reps-sepᵇ; reps-idx; reps-completeᵖ; copies-classify; copies-sep; repOf; repOf²;
         reps-mul-closed; reps-mul-comm; reps-mul-inv; S-mul-closed; S-mul-comm; S-mul-inv; S-24;
         ns-trip-length; all-trip-length)
open import Sovereign.Logic.Mat3Ring
  using (mm₃-assoc; mm₃-identityˡ; mm₃-identityʳ; cof₃; adj₃; mm₃-adjʳ; mm₃-adjˡ;
         minv; left-inv→det≠0; det≠0→inv; det-minv≠0; mm₃-det-closed)
open import Sovereign.Algebra.Jacobian.CRTDet using (detT)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; negate; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃; det₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.PlaneCanon27
  using (GoodPair; SamePlane; SamePlane-sym; SamePlane-trans; SamePlane→GoodPair; SamePlane-scale; SamePlane-U+;
         SamePlane-gen-eq; SamePlane→LinIndep₂; fnz⊗; canonRepᵐ; shrink; canon-ex; canon-uni;
         allInv→GoodPair; GoodPair→allInv; noEig→GoodPair; GoodPair→noEig;
         goodRep→canonᵐ; goodRepᵐ-of; canon-uni-coords; canon-ex-coords;
         lin₂; InPl; InPl-eq; InPl-U; InPl-V; coords₈; good-shrink≠0; solve₁; plane-with-I)
open import Sovereign.Logic.PlaneTransport27
  using (mm₃-lin₂; InPl-act; act-inv; act-invʳ; SamePlane-act; SamePlane-self; GoodPair-act;
         GoodPair-act⁻¹; through-X-uni; through-X-ex)
open import Sovereign.Logic.PlaneOrbits27
  using (stab-scalar; stab-scalar-rep; nrm?; nrm-scale→one; nrm-orbit-inj; samePlane-act-scale;
         pull-same; inPl→InSpan; orbit-rep-inj; orbit-inj; ZR-eq; copy-ZR)
open import Sovereign.Logic.PlaneSameOrbit27
  using (noEig-diag; no-eigᵐ-shear; no-eigᵐ→GoodPair; basis-eq; d≠0; same-orbit-gen; same-orbit)
open import Sovereign.Logic.DetP27
  using (P27; detT-P27; detT-P27±1)
open import Sovereign.Logic.NrmCount27
  using (nrm?ᶜ; nrmInv?; nrmCount; nrmCount-5616; nrmCount·2; copies·nrmCount; nrmInv?-coords; nrm?ᶜ-mk)
open import Sovereign.Logic.PlaneSurj27
  using (GoodPair-U-inv; good-00→noEig; good-in-copy; det≠0→fnz≠0; nrm?-scale; det₃-scale; orbit-surj)
open import Sovereign.Logic.PlaneBij27
  using (Canon; GoodPlane; image-good; image; same-plane-refl; same-plane-sym; same-plane-trans;
         ClassBij; surj→canon; canon-plane-bij; sumConst; sumConst-times; sumConst-readings;
         canon-count-144·5616; canon-count)
open import Sovereign.Logic.OrbitCount27
  using (mk; noEigCount; noEigCount-3456; GL3; GL3-11232;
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

-- 反序律在这两张具体表上由内核整表算出（单独探针里比只加载依赖多约 19–23 秒：成对探针三轮的读数，
-- 每轮同一个环境里「只加载依赖」与「加载依赖 + 这一条」各跑一次；全量门禁的总时间随环境负载波动
-- ——有记录的几次读数在 282–341 秒之间——不能拿门禁总时间来估这一条的开销）。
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

--------------------------------------------------------------------------------
-- 11. frob27 的 11 条轨道（2026-12-16）：Logic.Orbit11
--     Orbit11 = Fin 11，下标 0–2 是不动点、3–10 是 8 个循环；成员表取自 Transition27
--     既有的 11 份数据，没有新数据。带「内核逐个判定」的条目都是对 27 个状态
--     （× 11 个下标）逐个计算后一次 refl。
--     负控制 neg/NegOrbit11Missing.agda、neg/NegOrbit11Twice.agda 各改错一格，被内核报否。
--------------------------------------------------------------------------------

-- 两个下标单独起名（类型写在签名里：裸的 fsuc 链只能推出 Fin 5，带标注的括号又不能作中缀操作数）。
chk-o0 : Orbit11
chk-o0 = fzero

chk-o5 : Orbit11
chk-o5 = fsuc (fsuc (fsuc (fsuc (fsuc fzero))))

-- 具体取值（内核计算）：原点归到下标 0（不动点），(2,1,0) 归到下标 5（循环 3 的第二个成员）。
chk-classify-origin : classify27 (fzero , fzero , fzero) ≡ chk-o0
chk-classify-origin = refl

chk-classify-210 : classify27 ((fsuc (fsuc fzero)) , fsuc fzero , fzero) ≡ chk-o5
chk-classify-210 = refl

-- ★ 穷尽：每个状态落在它被归到的那条轨道里。
chk-orbit11-correct : ∀ s → inMembers s (classify27 s) ≡ true
chk-orbit11-correct = classify27-correct

-- ★ 唯一：含 s 的轨道只有 classify27 s 这一条。
chk-orbit11-unique : ∀ s o → inMembers s o ≡ true → o ≡ classify27 s
chk-orbit11-unique = classify27-unique

-- ★ 两两不交：两条轨道有公共成员 ⇒ 是同一条。
chk-orbit11-disjoint : ∀ o o′ s →
  inMembers s o ≡ true → inMembers s o′ ≡ true → o ≡ o′
chk-orbit11-disjoint = orbit11-disjoint

-- ★ frob27 保持每条轨道。
chk-orbit11-closed : ∀ o s → inMembers s o ≡ true → inMembers (frob27 s) o ≡ true
chk-orbit11-closed = members-closed

-- ★ 27 个列出的成员里，每个状态恰出现一次（穷尽 + 无重复）。
chk-orbit11-once : ∀ s → length (filter (decEqState27 s) all-members) ≡ 1
chk-orbit11-once = state27-once

-- ★ 不动点的轨道各 1 个成员，循环的轨道各 3 个。
chk-orbit11-length : ∀ o → length (members o) ≡ orbit11-size o
chk-orbit11-length = orbit11-length

-- 成员共 27 个、轨道共 11 条（内核归约）。
chk-orbit11-members : length all-members ≡ 27
chk-orbit11-members = all-members-length

chk-orbit11-count : length (allFin 11) ≡ 11
chk-orbit11-count = orbit11-count

-- ★ 每条轨道非空：代表元分类回到自己所在的轨道。
chk-orbit11-rep : ∀ o → classify27 (orbit-rep o) ≡ o
chk-orbit11-rep = classify27-rep

--------------------------------------------------------------------------------
-- 12. 平移不变关系 ≅ 差集（2026-12-16）：Logic.TransInv27
--     State27 的加法群结构从 GF27 搬运（群律沿 st27-toGF 的单射）。带 ★ 的是实质定理。
--     负控制 neg/NegTransInvClassify.agda（去掉「平移不变」前提后同一个等式不成立）、
--     neg/NegSubShift.agda（把 sub27-shift 的右边写错）被内核报否。
--------------------------------------------------------------------------------

-- 具体取值（内核计算）：(0 + e1) − (e1 + e1) ≡ 0 − e1，两边都是 (2,0,0)。
chk-e1-27 : State27
chk-e1-27 = fsuc fzero , fzero , fzero

chk-sub27-shift-sample :
  add27 (add27 chk-origin27 chk-e1-27) (neg27 (add27 chk-e1-27 chk-e1-27)) ≡
  add27 chk-origin27 (neg27 chk-e1-27)
chk-sub27-shift-sample = refl

-- 群律（从 GF27 搬运）
chk-add27-comm : ∀ s t → add27 s t ≡ add27 t s
chk-add27-comm = add27-comm

chk-add27-assoc : ∀ s t u → add27 (add27 s t) u ≡ add27 s (add27 t u)
chk-add27-assoc = add27-assoc

chk-add27-identityˡ : ∀ s → add27 origin27 s ≡ s
chk-add27-identityˡ = add27-identityˡ

chk-add27-identityʳ : ∀ s → add27 s origin27 ≡ s
chk-add27-identityʳ = add27-identityʳ

chk-add27-inverseˡ : ∀ s → add27 (neg27 s) s ≡ origin27
chk-add27-inverseˡ = add27-inverseˡ

chk-add27-inverseʳ : ∀ s → add27 s (neg27 s) ≡ origin27
chk-add27-inverseʳ = add27-inverseʳ

-- ★ 平移不改变差：(t + u) − (s + u) ≡ t − s。
chk-sub27-shift : ∀ t s u →
  add27 (add27 t u) (neg27 (add27 s u)) ≡ add27 t (neg27 s)
chk-sub27-shift = sub27-shift

-- ★ 差集关系平移不变。
chk-diffRel27-invariant : ∀ D → TransInv27 (diffRel27 D)
chk-diffRel27-invariant = diffRel27-invariant

-- ★ 平移不变的 R 等于由自己原点那一行造出的关系（表层面的相等）。
chk-trans-inv-classify : (R : Rel27) → TransInv27 R → diffRel27 (relDiff27 R) ≡ R
chk-trans-inv-classify = trans-inv-classify

-- ★ 另一个方向的往返（逐点）。
chk-relDiff27-diffRel27 : ∀ D d → relDiff27 (diffRel27 D) d ≡ D d
chk-relDiff27-diffRel27 = relDiff27-diffRel27

-- ★ State27 → Bool ≅ Fin (2 ^ 27) 的两个往返。
chk-fin-stateFun-round : ∀ D s → finToStateFun (stateFunToFin D) s ≡ D s
chk-fin-stateFun-round = fin-stateFun-round

chk-stateFun-fin-round : ∀ k → stateFunToFin (finToStateFun k) ≡ k
chk-stateFun-fin-round = stateFun-fin-round

--------------------------------------------------------------------------------
-- 13. 既平移不变又 Frobenius 不变（2026-12-16）：Logic.FrobInv27
--     frob27 对 add27 / neg27 线性（从 GF27 的 frobenius-add、LF27、negF-is-scalar 搬运）。
--     对差集关系 R_D：「R_D 的 Frobenius 不变」⟺「D frob 不变」；frob 不变的 D 在每条轨道上
--     取常值，所以由 Orbit11 → Bool 决定。带 ★ 的是实质定理。
--     负控制 neg/NegFrobInvSingle.agda（差集不 frob 不变时逐点等式不成立）、
--     neg/NegFrobInvClassify.agda（去掉「Frobenius 不变」前提后分类等式不成立）被内核报否。
--------------------------------------------------------------------------------

-- 具体取值（内核计算；数值由独立 Python 模型算出，不手打）：frob27 (010) ≡ (210)，
-- 取一个不是不动点的状态。
chk-010-27 : State27
chk-010-27 = fzero , fsuc fzero , fzero

chk-frob27-010 : frob27 chk-010-27 ≡ (fsuc (fsuc fzero) , fsuc fzero , fzero)
chk-frob27-010 = refl

-- frob27 的线性
chk-frob27-origin27 : frob27 origin27 ≡ origin27
chk-frob27-origin27 = frob27-origin27

chk-frob27-add : ∀ s t → frob27 (add27 s t) ≡ add27 (frob27 s) (frob27 t)
chk-frob27-add = frob27-add

chk-frob27-neg : ∀ s → frob27 (neg27 s) ≡ neg27 (frob27 s)
chk-frob27-neg = frob27-neg

chk-frob27-sub : ∀ t s →
  frob27 (add27 t (neg27 s)) ≡ add27 (frob27 t) (neg27 (frob27 s))
chk-frob27-sub = frob27-sub

-- 每个成员都是代表元的 frob27 迭代（Orbit11 补的一条，内核逐个判定）。
chk-members-generated : ∀ o s → inMembers s o ≡ true →
  (s ≡ orbit-rep o) ⊎ (s ≡ frob27 (orbit-rep o)) ⊎ (s ≡ frob27 (frob27 (orbit-rep o)))
chk-members-generated = members-generated

-- ★ R_D 的 Frobenius 不变 ⟺ D frob 不变
chk-frobInv-diff→ : (D : State27 → Bool) → (∀ d → D (frob27 d) ≡ D d) →
                   FrobInv27 (diffRel27 D)
chk-frobInv-diff→ = frobInv-diff→

chk-frobInv-diff← : (D : State27 → Bool) → FrobInv27 (diffRel27 D) →
                   ∀ d → D (frob27 d) ≡ D d
chk-frobInv-diff← = frobInv-diff←

-- ★ frob 不变的 D 在每条轨道上取常值
chk-orbit-constant : (D : State27 → Bool) → (∀ d → D (frob27 d) ≡ D d) →
                     ∀ o s → inMembers s o ≡ true → D s ≡ D (orbit-rep o)
chk-orbit-constant = orbit-constant

chk-orbit-const : (D : State27 → Bool) → (∀ d → D (frob27 d) ≡ D d) →
                  ∀ s → D s ≡ D (orbit-rep (classify27 s))
chk-orbit-const = orbit-const

-- ★ 两个方向的往返
chk-orbitFun-round : ∀ B o → diff→orbitFun (orbitFun→diff B) o ≡ B o
chk-orbitFun-round = orbitFun-round

chk-diff-round : (D : State27 → Bool) → (∀ d → D (frob27 d) ≡ D d) →
                 ∀ s → orbitFun→diff (diff→orbitFun D) s ≡ D s
chk-diff-round = diff-round

-- ★ 这样的 R，它的原点那一行 frob 不变。
chk-relDiff27-frob-inv : (R : Rel27) → TransInv27 R → FrobInv27 R →
                        ∀ d → relDiff27 R (frob27 d) ≡ relDiff27 R d
chk-relDiff27-frob-inv = relDiff27-frob-inv

-- ★ 分类（表层面）：既平移不变又 Frobenius 不变的 R，等于由「原点那一行在 11 个轨道上的值」
--   造出的差集关系。
chk-trans-frob-inv-classify : (R : Rel27) → TransInv27 R → FrobInv27 R →
  diffRel27 (orbitFun→diff (diff→orbitFun (relDiff27 R))) ≡ R
chk-trans-frob-inv-classify = trans-frob-inv-classify

-- ★ Orbit11 → Bool ≅ Fin (2 ^ 11) 的两个往返。
chk-fin-orbitFun-round : ∀ B o → finToOrbitFun (orbitFunToFin B) o ≡ B o
chk-fin-orbitFun-round = fin-orbitFun-round

chk-orbitFun-fin-round : ∀ k → orbitFunToFin (finToOrbitFun k) ≡ k
chk-orbitFun-fin-round = orbitFun-fin-round

-- 个数（内核归约）：2 ^ 11 ≡ 2048，2 ^ 27 ≡ 134217728。
chk-orbit-fun-count : 2 ^ 11 ≡ 2048
chk-orbit-fun-count = refl

chk-state-fun-count : 2 ^ 27 ≡ 134217728
chk-state-fun-count = refl

--------------------------------------------------------------------------------
-- 14. 反射（2026-12-16）：Logic.Reflection27
--     State27 上的反射 neg27 = 逐分量取负。按宪法（constitution-amendment-v2.5-1 §一）底层是标准三进制
--     {0,1,2}，反射就是底层的取负；这一节是「Sovereign 推断系统」设计稿 P0 在标准底座上的对应物。
--     负控制 neg/NegReflectionFixedCount.agda（不动点个数写成 3）、neg/NegReflectionTrich.agda
--     （三分手去掉第三种）、neg/NegReflectionStep.agda（把「反射 = 连步两次」写成「与单步交换」）被内核报否。
--------------------------------------------------------------------------------

-- ★ 对合
chk-neg27² : ∀ s → neg27 (neg27 s) ≡ s
chk-neg27² = neg27²

-- ★ 唯一不动点是原点
chk-neg27-fixed-unique : ∀ s → neg27 s ≡ s → s ≡ origin27
chk-neg27-fixed-unique = neg27-fixed-unique

-- 计数（内核）
chk-neg27-fixed-count : length neg27-fixed-list ≡ 1
chk-neg27-fixed-count = neg27-fixed-count

chk-neg27-nonfixed-count : length neg27-nonfixed-list ≡ 26
chk-neg27-nonfixed-count = neg27-nonfixed-count

chk-neg27-pair-count : length neg27-lower-list ≡ 13
chk-neg27-pair-count = neg27-pair-count

chk-neg27-orbit-count : length neg27-rep-list ≡ 14
chk-neg27-orbit-count = neg27-orbit-count

-- ★ 三分手：每个状态要么不动，要么自己编码较小，要么它的反态编码较小
chk-neg27-trich : ∀ s →
  (neg27 s ≡ s) ⊎
  (toℕ (st27-code s) < toℕ (st27-code (neg27 s))) ⊎
  (toℕ (st27-code (neg27 s)) < toℕ (st27-code s))
chk-neg27-trich = neg27-trich

-- ★ 较小的一半被反射映到另一半
chk-neg27-lower-swap : ∀ s →
  toℕ (st27-code s) < toℕ (st27-code (neg27 s)) →
  (toℕ (st27-code (neg27 s)) < toℕ (st27-code s)) → ⊥
chk-neg27-lower-swap = neg27-lower-swap

-- ★ 反射与 Frobenius 交换
chk-neg27-frob : ∀ s → neg27 (frob27 s) ≡ frob27 (neg27 s)
chk-neg27-frob = neg27-frob

-- ★ 反射把 +1 步变成 −1 步（= 连步两次）
chk-neg27-step : ∀ j s → neg27 (stepAt27 j s) ≡ stepAt27 j (stepAt27 j (neg27 s))
chk-neg27-step = neg27-step

--------------------------------------------------------------------------------
-- 15. 转移群（2026-12-16）：Logic.Group81 —— G = { x ↦ F^k(x) + s | k ∈ Z/3, s ∈ GF(3)³ }，阶 81
--     Fin 3 的加法群、轨道数都复用库内件，不另写：add3 / neg3 与律来自
--     Synthesis.Representation.SL23Cayley / Fin3Semiring（「GF(3) 运算的公共底座」），
--     numOrbitsOf 来自 Algebra.GroupTheory.BurnsideMain。
--     两条轨道数在这里只引用 Group81 的定理、不重算（那边是对闭项的 refl 归约）。
--     负控制 neg/NegGroup81OrbitStates.agda（状态轨道数写成 2）、
--     neg/NegGroup81OrbitCells.agda（格子轨道数写成 10）被内核报否。
--------------------------------------------------------------------------------

-- Fin 3 上只补了一条：左逆元（库里只有右逆元 neg3-inv）
chk-add3-invˡ : ∀ x → add3 (neg3 x) x ≡ fzero
chk-add3-invˡ = add3-invˡ

-- F^k ∘ F^k′ = F^(k + k′)（用到 F³ = id）
chk-frobPow-comp : ∀ k k′ x → frobPow (add3 k k′) x ≡ frobPow k (frobPow k′ x)
chk-frobPow-comp = frobPow-comp

-- ★ 五条群律（载体 Fin 81）
chk-⊙81-assoc : ∀ g h i → (g ⊙81 h) ⊙81 i ≡ g ⊙81 (h ⊙81 i)
chk-⊙81-assoc = ⊙81-assoc

chk-⊙81-identityˡ : ∀ g → ε81 ⊙81 g ≡ g
chk-⊙81-identityˡ = ⊙81-identityˡ

chk-⊙81-identityʳ : ∀ g → g ⊙81 ε81 ≡ g
chk-⊙81-identityʳ = ⊙81-identityʳ

chk-⊙81-inverseˡ : ∀ g → inv81 g ⊙81 g ≡ ε81
chk-⊙81-inverseˡ = ⊙81-inverseˡ

chk-⊙81-inverseʳ : ∀ g → g ⊙81 (inv81 g) ≡ ε81
chk-⊙81-inverseʳ = ⊙81-inverseʳ

-- ★ 在 27 个状态上的作用
chk-act81-ε : ∀ x → act81 ε81 x ≡ x
chk-act81-ε = act81-ε

chk-act81-⊙ : ∀ g h x → act81 (g ⊙81 h) x ≡ act81 g (act81 h x)
chk-act81-⊙ = act81-⊙

-- ★ 传递：把原点送到 x 的群元是「纯平移 x」
chk-orbit81-all : ∀ x → act81 (mkP (fzero , st27-decode x)) (st27-code origin27) ≡ x
chk-orbit81-all = orbit81-all

-- ★ 轨道数：状态 1 条；729 个格子的对角作用 11 条
chk-num-orbits-of-states : numOrbitsOf G81 A81 ≡ 1
chk-num-orbits-of-states = numOrbits-of-states

chk-num-orbits-of-cells : numOrbitsOf G81 A81² ≡ 11
chk-num-orbits-of-cells = numOrbits-of-cells

-- ★ 状态机的坐标步进 = 平移 x ↦ x + e_j
chk-step27-add : ∀ j s → stepAt27 j s ≡ add27 s (unit27 j)
chk-step27-add = step27-add

--------------------------------------------------------------------------------
-- 16. F₂₇ 的 144 份（2026-12-16）：Logic.F27Copies —— S(N) = { x·I + y·N + z·N² }，N 没有 F₃ 特征值
--     两条全枚举（copies-144、ok-gen-all）只在 F27Copies 里算一次；这里只引用定理，不重算。
--     负控制 neg/NegF27CopiesCount.agda（计数写成 143）、neg/NegF27ScalarNoEig.agda（纯量元也说成无特征值）、
--     neg/NegF27ScalarDistinct.agda（以 I₃ 为生成元也说成两两不同）、
--     neg/NegF27TransposeInCopy.agda（把 N₃ 的转置说成属于 N₃ 那一份）被内核报否。
--------------------------------------------------------------------------------

-- ★ 无特征值、并且自身就是代表元的 N 恰 144 个
chk-copies-144 : copies ≡ 144
chk-copies-144 = copies-144

-- ★ 逐生成元事实对全部无特征值矩阵成立
chk-ok-gen-all : ∀ a b c d e f g h i → OkP a b c d e f g h i
chk-ok-gen-all = ok-gen-all

-- 库里那一份（M40 的 N₃）：类型由被引用的定理推得，这里不重写
chk-N²₃-square = N²₃-square

chk-N₃-cube = N₃-cube

chk-F27-closed = F27-closed

chk-F27-comm = F27-comm

chk-F27-inv = F27-inv

chk-F27-nonscalar-noEig = F27-nonscalar-noEig

chk-F27-scalar-eig = F27-scalar-eig

chk-N₃-no-eig = N₃-no-eig

--------------------------------------------------------------------------------
-- 17. F27Copies 的命题层（2026-12-16）：Logic.F27Span —— 布尔判据接到库里的 par（M38）/ inSpan（M25）
--     本件没有全枚举：布尔事实都是 F27Copies 已验过的闭等式，这里只引用定理。
--     负控制 neg/NegF27SpanTransposeMember.agda（命题层把 N₃ 的转置说成 M40 那一份的成员，见证取参数 (0,1,0)）、
--     neg/NegF27SpanInvZero.agda（命题层说零矩阵在那一份里有逆）被内核报否，各恰好一个 [UnequalTerms]。
--------------------------------------------------------------------------------

-- span-par 就是库里的 par（M40 的 par-read 对一般 N 的版本）
chk-span-par-read = span-par-read

-- ★★ 布尔判据为 true ⟹ 库里的 inSpan
chk-in-span?→InSpan = in-span?→InSpan

-- ★★ 库里的 inSpan ⟹ 布尔判据为 true
chk-InSpan→in-span? = InSpan→in-span?

-- ★ M40 那一份：乘法封闭、交换、求逆（命题层，对任意两个成员）
chk-F27-closedᵖ = F27-closedᵖ

chk-F27-commᵖ = F27-commᵖ

chk-F27-invᵖ = F27-invᵖ

-- 完备方向有牙：N₃ 的转置不在那一份里
chk-tr₃-N₃∉ = tr₃-N₃∉

--------------------------------------------------------------------------------
-- 18. F27Copies 的一般 N（2026-12-16）：Logic.F27Gen —— 五个合取项显式写成 GenP 并全枚举（3⁹ 个矩阵），
--     再经 F27Span 的桥读成命题。枚举只在 F27Gen 里算一次；这里只引用定理，不重算。
--     负控制 neg/NegF27GenNoHyp.agda（去掉「N 无特征值」这个前提）、
--     neg/NegF27GenTransposeRep.agda（把 N 的转置说成落在 S(rep N) 里）被内核报否，各恰好一个 [UnequalTerms]。
--------------------------------------------------------------------------------

-- ★ 对全部无特征值的 N，五个分量都成立
chk-gen-all : ∀ a b c d e f g h i → GenP a b c d e f g h i
chk-gen-all = gen-all

-- ★★ N、N² 落在 S(rep N) 里，(rep N)² 落在 S(N) 里（类型由被引用的定理推得，这里不重写）
chk-N-in-S-rep = N-in-S-rep

chk-N²-in-S-rep = N²-in-S-rep

chk-R²-in-S-N = R²-in-S-N

-- 非纯量元无特征值（逐个成员）；纯量元有特征值
chk-nonscalar-no-eig = nonscalar-no-eig

chk-scalar-eig-all = scalar-eig-all

--------------------------------------------------------------------------------
-- 19. S(N) = S(rep N) 与参数化单射（2026-12-16）：Logic.F27SpanEq —— 只用线性，不含枚举。
--     负控制 neg/NegF27SpanEqNoHyp.agda（去掉「N 无特征值」这个前提，仍说 S(N) ⊆ S(rep N)）、
--     neg/NegF27SpanEqScalarInj.agda（以 I₃ 为生成元的那一份也说成参数化单射）、
--     neg/NegF27SpanEqTransposeIn.agda（命题层：N 的转置落在 S(rep N) 里）被内核报否，各恰好一个 [UnequalTerms]。
--------------------------------------------------------------------------------

-- ★ 嵌套：R 的张成里有 N 与 N² ⟹ S(N) ⊆ S(R)（参数形式与库里 inSpan 的说法）
chk-span-par-nest = span-par-nest

chk-InSpan-nest = InSpan-nest

-- ★ sep-distinct 为 true ⟹ 被这串取值分开的两个元素相等
chk-sep-sound = sep-sound

-- ★★ 对全部无特征值的 N：M 落在 S(N) 里 ⟹ M 落在 S(rep N) 里；反方向
chk-S⊆rep = S⊆rep

chk-rep⊆S = rep⊆S

-- ★★ 参数化单射（逐位相等版与整矩阵判据版）
chk-span-inj = span-inj

chk-span-injᵇ = span-injᵇ

--------------------------------------------------------------------------------
-- 20. F₂₇ 的 144 个嵌入（2026-12-16）：Logic.F27MulLin + Logic.F27Reps —— 代表元表与它的内核判定。
--     枚举只在 F27Reps 里算一次（表上的布尔事实：平方、无特征值、两两不同、封闭 / 交换、求逆、两两分离、完备）；
--     这里只引用定理，不重算。一般 N 的三条（封闭 / 交换 / 求逆）与「24 个无特征值元」是命题层，不含枚举。
--     负控制 neg/NegF27RepsClassifyI.agda（把分类定理用到 N = I₃ 上：前提 noEig 被内核算成 false）、
--     neg/NegF27RepsSepSelf.agda（分离矩阵的对角线那一格也说成 true）、
--     neg/NegF27RepsIdxWrong.agda（第 0 个代表元的下标表查询结果说成 1）、
--     neg/NegF27RepsScalarNoEig.agda（一份里的纯量成员说成无特征值）被内核报否，各恰好一个 [UnequalTerms]。
--------------------------------------------------------------------------------

-- ★ mm₃ 的线性律（F27MulLin）：逐位合同、数乘、加法、有限和、双线性
chk-mm₃-cong = mm₃-cong

chk-mm₃-scaleˡ = mm₃-scaleˡ

chk-mm₃-scaleʳ = mm₃-scaleʳ

chk-mm₃-addˡ = mm₃-addˡ

chk-mm₃-addʳ = mm₃-addʳ

chk-mm₃-sumˡ = mm₃-sumˡ

chk-mm₃-sumʳ = mm₃-sumʳ

chk-mm₃-lin = mm₃-lin

-- ★ 表与完备性：表有 144 项；每个无特征值的 N，rep N 是表里的某一个（布尔判定，对 3⁹ 个矩阵全枚举）
chk-reps-144 = reps-144

chk-reps-complete = reps-complete

-- ★ 两两分离（布尔判定，144 × 144 格）；表里每个代表元查到自己的下标
chk-reps-sepᵇ = reps-sepᵇ

chk-reps-idx = reps-idx

-- ★ 完备的命题读法：对每个无特征值的 N，存在下标 k，rep N 与 repOf k 逐位相同
chk-reps-completeᵖ = reps-completeᵖ

-- ★★ 每个 S(N) 都是表里的某一份（对任意 M：M ∈ S(N) ⟺ M ∈ S(repOf k)）；表里不同的两份不同
chk-copies-classify = copies-classify

chk-copies-sep = copies-sep

-- ★ 表里每一份：对乘法封闭、乘法交换、非零元有逆（逆仍在份里）
chk-reps-mul-closed = reps-mul-closed

chk-reps-mul-comm = reps-mul-comm

chk-reps-mul-inv = reps-mul-inv

-- ★★ 一般 N：每份 S(N) 对乘法封闭、乘法交换、非零元有逆（逆仍在份里）
chk-S-mul-closed = S-mul-closed

chk-S-mul-comm = S-mul-comm

chk-S-mul-inv = S-mul-inv

-- ★★ 每份的成员按参数分：非纯量参数（24 个）给出的成员无特征值、两两不同；纯量成员（3 个）有特征值；
--     无特征值的成员都由非纯量参数给出
chk-S-24 = S-24

chk-ns-trip-length = ns-trip-length

chk-all-trip-length = all-trip-length

-- 21. 3×3 矩阵环的律（2026-12-16）：Logic.Mat3Ring —— 结合、单位、伴随矩阵给出的逆恒等式，「有逆 ⟺ 行列式不为零」。
--     只引用，不重算（全枚举在 Logic.Mat3Ring 里算一次：对 3⁹ 个矩阵验证 M·adj₃ M 与 adj₃ M·M 都等于 (det₃ M)·I₃，
--     以及 det₃ M ≡ T₀ ⇒ 候选里有一个非零核向量）。
--     负控制 neg/NegMat3RingAssocSwap.agda（把结合律中间的两个因子对调）、
--     neg/NegMat3RingAdjNoTranspose.agda（伴随矩阵不转置）、
--     neg/NegMat3RingKerIdentity.agda（单位矩阵被说成有非零核向量）、
--     neg/NegMat3RingZeroInv.agda（零矩阵被说成有右逆）被内核报否，各恰好一个 [UnequalTerms]。

-- ★ 结合律（逐位）
chk-mm₃-assoc = mm₃-assoc

-- ★ 左、右单位律（逐位）
chk-mm₃-identityˡ = mm₃-identityˡ

chk-mm₃-identityʳ = mm₃-identityʳ

-- ★ 逆恒等式：M·adj₃ M、adj₃ M·M 都逐位等于 (det₃ M) ⊗ I₃
chk-mm₃-adjʳ = mm₃-adjʳ

chk-mm₃-adjˡ = mm₃-adjˡ

-- ★★ 有左逆的矩阵行列式不为零；逆的行列式也不为零
chk-left-inv→det≠0 = left-inv→det≠0

chk-det-minv≠0 = det-minv≠0

-- ★★ 行列式不为零的矩阵有双边的逆（逆是 minv）；两个这样的矩阵的乘积行列式也不为零
chk-det≠0→inv = det≠0→inv

chk-mm₃-det-closed = mm₃-det-closed

-- 22. 过 I 的全可逆平面的规范形（2026-12-16）：Logic.PlaneCanon27 —— 存在性、唯一性、与坐标判据的桥。
--     全部是结构证明，没有枚举（换基下的线性无关走 2×2 行列式乘法恒等式）；这里只引用，
--     并让内核在具体例子上算一遍。例子由 Python 全枚举给出（engineering/kernel_checks/probe-27-bridge/examples_planecanon.py）：
--     字典序第一个 goodRep；goodRep 的个数独立复算为 576。
--     负控制 neg/NegPlaneCanonUniNeedsCanon.agda（同一平面的 2 倍被当成规范代表元）、
--     neg/NegPlaneCanonGoodSingular.agda（规范但含奇异元的 N 被说成全可逆）、
--     neg/NegPlaneCanonExNeedsNonscalar.agda（纯量矩阵被说成满足存在性的前提）、
--     neg/NegPlaneCanonIndepOneSided.agda（只有单侧包含就宣称线性无关）被内核报否，各恰好一个 [UnequalTerms]。

-- 引用
chk-SamePlane→LinIndep₂ = SamePlane→LinIndep₂

chk-SamePlane→GoodPair = SamePlane→GoodPair

chk-SamePlane-scale = SamePlane-scale

chk-SamePlane-U+ = SamePlane-U+

chk-SamePlane-gen-eq = SamePlane-gen-eq

chk-fnz⊗ = fnz⊗

-- ★ 存在性与唯一性
chk-canon-ex = canon-ex

chk-canon-uni = canon-uni

-- ★ 矩阵判据与坐标判据的桥
chk-allInv→GoodPair = allInv→GoodPair

chk-GoodPair→allInv = GoodPair→allInv

chk-noEig→GoodPair = noEig→GoodPair

chk-GoodPair→noEig = GoodPair→noEig

chk-goodRep→canonᵐ = goodRep→canonᵐ

chk-goodRepᵐ-of = goodRepᵐ-of

chk-canon-uni-coords = canon-uni-coords

chk-canon-ex-coords = canon-ex-coords

-- 具体例子：R₀ = mk T₀ 0 1 0 1 1 1 1 0，字典序第一个 goodRep
R₀ : Mat₃
R₀ = mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀

-- 内核算：它的坐标满足 goodRep
chk-goodRep-R₀ : goodRep T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀ ≡ true
chk-goodRep-R₀ = refl

-- 所以 span{I, R₀} 全可逆
chk-GoodPair-R₀ : GoodPair I₃ R₀
chk-GoodPair-R₀ = allInv→GoodPair T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀ refl

-- 2·R₀ 与 R₀ 张成同一平面
R₂ : Mat₃
R₂ p q = T₂ ⊗ (R₀ p q)

chk-sameplane-R₂ : SamePlane I₃ R₀ I₃ R₂
chk-sameplane-R₂ = SamePlane-scale I₃ R₀ T₂ (λ ())

-- 但 2·R₀ 不是规范代表元：首个非零分量是 2（唯一性里「两边都是规范代表元」这个前提不能去掉）
chk-canonRepᵐ-R₂ : canonRepᵐ R₂ ≡ false
chk-canonRepᵐ-R₂ = refl

-- N₁ = R₀ + I：(1 , 1) 位不是零，但 span{I, N₁} = span{I, R₀}
N₁ : Mat₃
N₁ = mk T₁ T₀ T₁ T₀ T₂ T₁ T₁ T₁ T₁

-- N₁ − N₁₁·I = R₀（9 个位置逐个算）
chk-shrink-N₁ : ∀ φ ψ → shrink N₁ φ ψ ≡ R₀ φ ψ
chk-shrink-N₁ fzero fzero = refl
chk-shrink-N₁ fzero (fsuc fzero) = refl
chk-shrink-N₁ fzero (fsuc (fsuc fzero)) = refl
chk-shrink-N₁ (fsuc fzero) fzero = refl
chk-shrink-N₁ (fsuc fzero) (fsuc fzero) = refl
chk-shrink-N₁ (fsuc fzero) (fsuc (fsuc fzero)) = refl
chk-shrink-N₁ (fsuc (fsuc fzero)) fzero = refl
chk-shrink-N₁ (fsuc (fsuc fzero)) (fsuc fzero) = refl
chk-shrink-N₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- 所以 span{I, N₁} 全可逆（全可逆只看平面）
chk-GoodPair-N₁ : GoodPair I₃ N₁
chk-GoodPair-N₁ =
  SamePlane→GoodPair I₃ R₀ I₃ N₁
    (SamePlane-sym I₃ N₁ I₃ R₀
      (SamePlane-trans I₃ N₁ I₃ (shrink N₁) I₃ R₀
        (SamePlane-U+ I₃ N₁ (negate T₁))
        (SamePlane-gen-eq I₃ (shrink N₁) R₀ chk-shrink-N₁)))
    chk-GoodPair-R₀

-- 存在性在 N₁ 上的输出（前提 firstNonZero (coords₈ (shrink N₁)) ≢ T₀：内核算出它是 T₁）
ex-N₁ = canon-ex N₁ (λ ()) chk-GoodPair-N₁

-- ★ 给出的 r 是规范代表元（内核算）、span{I, r} 全可逆、与 span{I, N₁} 同一平面
chk-canon-ex-N₁-rep : canonRepᵐ (proj₁ ex-N₁) ≡ true
chk-canon-ex-N₁-rep = refl

chk-canon-ex-N₁-good : GoodPair I₃ (proj₁ ex-N₁)
chk-canon-ex-N₁-good = proj₁ (proj₂ (proj₂ ex-N₁))

chk-canon-ex-N₁-same : SamePlane I₃ N₁ I₃ (proj₁ ex-N₁)
chk-canon-ex-N₁-same = proj₂ (proj₂ (proj₂ ex-N₁))

-- ★ 唯一性（平凡实例：R₀ 与自己）；非平凡的实例要两个不同的规范代表元，它们不可能张成同一平面
chk-canon-uni-R₀ : ∀ φ ψ → R₀ φ ψ ≡ R₀ φ ψ
chk-canon-uni-R₀ =
  canon-uni R₀ R₀ refl refl ((λ M m → m) , (λ M m → m))

-- 23. 可逆矩阵左乘的搬运（2026-12-16）：Logic.PlaneTransport27 + Logic.PlaneCanon27 §6。
--     全部是结构证明，没有枚举；这里只引用，并让内核在具体例子上算一遍。
--     例子由 Python 全枚举给出（engineering/kernel_checks/probe-27-bridge/examples_pltransport.py）：
--     字典序第一个可逆矩阵 X；过 X 的两个平面；through-X-ex 在它们上应当返回的规范代表元。
--     负控制 neg/NegPlaneTransportActNeedsInvertible.agda（左乘奇异矩阵后全可逆不再保持）、
--     neg/NegPlaneTransportExNeedsInvertible.agda（X = 零矩阵时存在性的结论为假）、
--     neg/NegPlaneWithINeedsGood.agda（过 I 但不全可逆的平面：非零的奇异元被说成可逆）
--     被内核报否，各恰好一个 [UnequalTerms]。

-- 引用：搬运
chk-mm₃-lin₂ = mm₃-lin₂

chk-InPl-act = InPl-act

chk-act-inv = act-inv

chk-act-invʳ = act-invʳ

chk-SamePlane-act = SamePlane-act

chk-GoodPair-act = GoodPair-act

chk-GoodPair-act⁻¹ = GoodPair-act⁻¹

-- 引用：过 I 的抽象平面 = span{I, r}
chk-plane-with-I = plane-with-I

chk-good-shrink≠0 = good-shrink≠0

chk-solve₁ = solve₁

-- ★ 过可逆矩阵 X 的全可逆平面 = X·span{I, r}：存在性与单射
chk-through-X-ex = through-X-ex

chk-through-X-uni = through-X-uni

-- 例子 1：X = mk T₀ T₀ T₁ T₀ T₁ T₀ T₁ T₀ T₀（字典序第一个可逆矩阵），平面 = X·span{I, R₀}
X : Mat₃
X = mk T₀ T₀ T₁ T₀ T₁ T₀ T₁ T₀ T₀

chk-det-X : det₃ X ≡ T₂
chk-det-X = refl

ne-X : det₃ X ≢ T₀
ne-X = λ ()

U₁ : Mat₃
U₁ = mm₃ X I₃

V₁ : Mat₃
V₁ = mm₃ X R₀

-- X·R₀（9 个位置逐个算，与 Python 的输出相同）
chk-V₁ : ∀ φ ψ → V₁ φ ψ ≡ (mk T₁ T₁ T₀ T₀ T₁ T₁ T₀ T₀ T₁) φ ψ
chk-V₁ fzero fzero = refl
chk-V₁ fzero (fsuc fzero) = refl
chk-V₁ fzero (fsuc (fsuc fzero)) = refl
chk-V₁ (fsuc fzero) fzero = refl
chk-V₁ (fsuc fzero) (fsuc fzero) = refl
chk-V₁ (fsuc fzero) (fsuc (fsuc fzero)) = refl
chk-V₁ (fsuc (fsuc fzero)) fzero = refl
chk-V₁ (fsuc (fsuc fzero)) (fsuc fzero) = refl
chk-V₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- 逆的两侧：X⁻¹·(X·R₀) = R₀、X·(X⁻¹·R₀) = R₀（9 个位置逐个算）
chk-act-inv-X : ∀ φ ψ → mm₃ (minv X) (mm₃ X R₀) φ ψ ≡ R₀ φ ψ
chk-act-inv-X fzero fzero = refl
chk-act-inv-X fzero (fsuc fzero) = refl
chk-act-inv-X fzero (fsuc (fsuc fzero)) = refl
chk-act-inv-X (fsuc fzero) fzero = refl
chk-act-inv-X (fsuc fzero) (fsuc fzero) = refl
chk-act-inv-X (fsuc fzero) (fsuc (fsuc fzero)) = refl
chk-act-inv-X (fsuc (fsuc fzero)) fzero = refl
chk-act-inv-X (fsuc (fsuc fzero)) (fsuc fzero) = refl
chk-act-inv-X (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

chk-act-invʳ-X : ∀ φ ψ → mm₃ X (mm₃ (minv X) R₀) φ ψ ≡ R₀ φ ψ
chk-act-invʳ-X fzero fzero = refl
chk-act-invʳ-X fzero (fsuc fzero) = refl
chk-act-invʳ-X fzero (fsuc (fsuc fzero)) = refl
chk-act-invʳ-X (fsuc fzero) fzero = refl
chk-act-invʳ-X (fsuc fzero) (fsuc fzero) = refl
chk-act-invʳ-X (fsuc fzero) (fsuc (fsuc fzero)) = refl
chk-act-invʳ-X (fsuc (fsuc fzero)) fzero = refl
chk-act-invʳ-X (fsuc (fsuc fzero)) (fsuc fzero) = refl
chk-act-invʳ-X (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- 平面全可逆：左乘保持全可逆
chk-GoodPair-U₁V₁ : GoodPair U₁ V₁
chk-GoodPair-U₁V₁ = GoodPair-act X I₃ R₀ ne-X chk-GoodPair-R₀

-- ★ 存在性在例子 1 上的输出：X = X·I 在平面里（InPl-U，再用 mm₃-identityʳ 把 X·I 换成 X）
ex-X = through-X-ex U₁ V₁ X chk-GoodPair-U₁V₁ ne-X
                 (InPl-eq U₁ V₁ (mm₃ X I₃) X (mm₃-identityʳ X) (InPl-U U₁ V₁))

-- 返回的 r 是规范代表元（内核算）
chk-through-X-ex-canon : canonRepᵐ (proj₁ ex-X) ≡ true
chk-through-X-ex-canon = refl

-- 而且就是 R₀（与 Python 的预测相同：拉回后是 span{I, R₀}，I = 1·I + 0·R₀，留下 R₀）
chk-through-X-ex-r : ∀ φ ψ → proj₁ ex-X φ ψ ≡ R₀ φ ψ
chk-through-X-ex-r fzero fzero = refl
chk-through-X-ex-r fzero (fsuc fzero) = refl
chk-through-X-ex-r fzero (fsuc (fsuc fzero)) = refl
chk-through-X-ex-r (fsuc fzero) fzero = refl
chk-through-X-ex-r (fsuc fzero) (fsuc fzero) = refl
chk-through-X-ex-r (fsuc fzero) (fsuc (fsuc fzero)) = refl
chk-through-X-ex-r (fsuc (fsuc fzero)) fzero = refl
chk-through-X-ex-r (fsuc (fsuc fzero)) (fsuc fzero) = refl
chk-through-X-ex-r (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

chk-through-X-ex-good : GoodPair I₃ (proj₁ ex-X)
chk-through-X-ex-good = proj₁ (proj₂ (proj₂ ex-X))

chk-through-X-ex-same : SamePlane U₁ V₁ X (mm₃ X (proj₁ ex-X))
chk-through-X-ex-same = proj₂ (proj₂ (proj₂ ex-X))

-- ★ 单射（平凡实例：同一个规范代表元）；非平凡的实例要两个不同的规范代表元给出同一个过 X 的平面，这不可能
chk-through-X-uni-R₀ : ∀ φ ψ → R₀ φ ψ ≡ R₀ φ ψ
chk-through-X-uni-R₀ =
  through-X-uni R₀ R₀ X ne-X refl refl ((λ M m → m) , (λ M m → m))

-- 例子 2：平面 = span{I, N₁}，N₁ 在平面里（InPl-V 给的成员关系 N₁ = 0·I + 1·N₁）
chk-det-N₁ : det₃ N₁ ≡ T₂
chk-det-N₁ = refl

ne-N₁ : det₃ N₁ ≢ T₀
ne-N₁ = λ ()

ex-N₁-X = through-X-ex I₃ N₁ N₁ chk-GoodPair-N₁ ne-N₁ (InPl-V I₃ N₁)

-- ★ 返回的规范代表元是 span{I, N₁⁻¹} 的规范形，不是 R₀（与 Python 的预测相同）：
--   拉回后 I = 0·(N₁⁻¹·I) + 1·(N₁⁻¹·N₁)，第一个系数是 0，留下的是 N₁⁻¹
chk-through-X-ex-N₁-canon : canonRepᵐ (proj₁ ex-N₁-X) ≡ true
chk-through-X-ex-N₁-canon = refl

chk-through-X-ex-N₁-r : ∀ φ ψ → proj₁ ex-N₁-X φ ψ ≡ (mk T₀ T₁ T₁ T₁ T₂ T₂ T₁ T₂ T₁) φ ψ
chk-through-X-ex-N₁-r fzero fzero = refl
chk-through-X-ex-N₁-r fzero (fsuc fzero) = refl
chk-through-X-ex-N₁-r fzero (fsuc (fsuc fzero)) = refl
chk-through-X-ex-N₁-r (fsuc fzero) fzero = refl
chk-through-X-ex-N₁-r (fsuc fzero) (fsuc fzero) = refl
chk-through-X-ex-N₁-r (fsuc fzero) (fsuc (fsuc fzero)) = refl
chk-through-X-ex-N₁-r (fsuc (fsuc fzero)) fzero = refl
chk-through-X-ex-N₁-r (fsuc (fsuc fzero)) (fsuc fzero) = refl
chk-through-X-ex-N₁-r (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- 过 I 的抽象形式直接用在例子 2 的平面上（成员关系取 InPl-U：I = 1·I + 0·N₁，留下 N₁）：
-- 返回 R₀（shrink N₁ = R₀，见 §22）
ex-pw = plane-with-I I₃ N₁ chk-GoodPair-N₁ (InPl-U I₃ N₁)

chk-plane-with-I-canon : canonRepᵐ (proj₁ ex-pw) ≡ true
chk-plane-with-I-canon = refl

chk-plane-with-I-r : ∀ φ ψ → proj₁ ex-pw φ ψ ≡ R₀ φ ψ
chk-plane-with-I-r fzero fzero = refl
chk-plane-with-I-r fzero (fsuc fzero) = refl
chk-plane-with-I-r fzero (fsuc (fsuc fzero)) = refl
chk-plane-with-I-r (fsuc fzero) fzero = refl
chk-plane-with-I-r (fsuc fzero) (fsuc fzero) = refl
chk-plane-with-I-r (fsuc fzero) (fsuc (fsuc fzero)) = refl
chk-plane-with-I-r (fsuc (fsuc fzero)) fzero = refl
chk-plane-with-I-r (fsuc (fsuc fzero)) (fsuc fzero) = refl
chk-plane-with-I-r (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

chk-plane-with-I-same : SamePlane I₃ N₁ I₃ (proj₁ ex-pw)
chk-plane-with-I-same = proj₂ (proj₂ (proj₂ ex-pw))

-- canon-ex 的前提可由 GoodPair 推出：N₁ 的 shrink 的首个非零分量不为 0
chk-good-shrink-N₁ : firstNonZero (coords₈ (shrink N₁)) ≢ T₀
chk-good-shrink-N₁ = good-shrink≠0 N₁ chk-GoodPair-N₁

-- 消元的实例：(s , t , c) = (1 , 0 , 1)、u = i = I 的某位、v = N₁ 的同一位 ⇒ u = i；
--   位置是变元时 T₁ ⊗ (I₃ φ ψ) 归约不了，所以 9 个位置逐个算
chk-solve₁-instance : ∀ φ ψ → I₃ φ ψ ≡ I₃ φ ψ
chk-solve₁-instance fzero fzero =
  solve₁ T₁ T₀ T₁ (N₁ fzero fzero) T₁ T₁ refl refl
chk-solve₁-instance fzero (fsuc fzero) =
  solve₁ T₁ T₀ T₀ (N₁ fzero (fsuc fzero)) T₀ T₁ refl refl
chk-solve₁-instance fzero (fsuc (fsuc fzero)) =
  solve₁ T₁ T₀ T₀ (N₁ fzero (fsuc (fsuc fzero))) T₀ T₁ refl refl
chk-solve₁-instance (fsuc fzero) fzero =
  solve₁ T₁ T₀ T₀ (N₁ (fsuc fzero) fzero) T₀ T₁ refl refl
chk-solve₁-instance (fsuc fzero) (fsuc fzero) =
  solve₁ T₁ T₀ T₁ (N₁ (fsuc fzero) (fsuc fzero)) T₁ T₁ refl refl
chk-solve₁-instance (fsuc fzero) (fsuc (fsuc fzero)) =
  solve₁ T₁ T₀ T₀ (N₁ (fsuc fzero) (fsuc (fsuc fzero))) T₀ T₁ refl refl
chk-solve₁-instance (fsuc (fsuc fzero)) fzero =
  solve₁ T₁ T₀ T₀ (N₁ (fsuc (fsuc fzero)) fzero) T₀ T₁ refl refl
chk-solve₁-instance (fsuc (fsuc fzero)) (fsuc fzero) =
  solve₁ T₁ T₀ T₀ (N₁ (fsuc (fsuc fzero)) (fsuc fzero)) T₀ T₁ refl refl
chk-solve₁-instance (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) =
  solve₁ T₁ T₀ T₁ (N₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) T₁ T₁ refl refl

-- 24. 稳定化子里只有纯量矩阵（2026-12-16）：Logic.PlaneOrbits27——第④段（808,704 的计数路线）的第一块。
--     结构证明；这里只引用，并让内核在一个具体例子上算。
--     负控制 neg/NegPlaneOrbitsNeedsZr.agda（去掉「Z·r 也在平面里」这个前提：Z = R₀ 在平面里，但 R₀·R₀ 不在）
--     被内核报否，恰好一个 [UnequalTerms]。

-- 引用
chk-stab-scalar = stab-scalar

chk-stab-scalar-rep = stab-scalar-rep

-- 例子：r = R₀，N₂ = R₀·R₀；(I , R₀ , N₂) 的参数化是单射（内核算 span-distinct? 为 true）
R₀² : Mat₃
R₀² = mm₃ R₀ R₀

chk-dist-R₀ : span-distinct? R₀ R₀² ≡ true
chk-dist-R₀ = refl

-- Z = I₃：在平面里，I₃·R₀ = R₀ 也在平面里；结论里的 c 被内核算成 T₁
chk-stab-I : proj₁ (stab-scalar R₀ R₀² I₃ chk-dist-R₀ (λ φ ψ → refl) (InPl-U I₃ R₀)
                          (InPl-eq I₃ R₀ R₀ (mm₃ I₃ R₀) (λ φ ψ → sym (mm₃-identityˡ R₀ φ ψ))
                                    (InPl-V I₃ R₀))) ≡ T₁
chk-stab-I = refl

-- 第④段第二小步（2026-12-16）：nrm-orbit-inj——同一个代表元下，归一化的 Y 由它给出的平面唯一确定。
--     负控制 neg/NegPlaneOrbitsNeedsNrm.agda（去掉「Y′ 归一化」：Y = R₀ 归一化，Y′ = 2·R₀ 可逆、
--     与 Y 给出同一个平面，但 Y ≠ Y′）被内核报否，恰好一个 [UnequalTerms]。
--     数值取自 probe-27-bridge/orbits_inj.py（det R₀ = 2、det (2·R₀) = 1、R₀ 归一化而 2·R₀ 不归一化）。

-- 引用
chk-nrm-scale→one = nrm-scale→one

chk-nrm-orbit-inj = nrm-orbit-inj

chk-samePlane-act-scale = samePlane-act-scale

-- 例子：R₀ 归一化（首个非零分量在 (0 , 2) 位，是 1），det R₀ = 2；2·R₀ 可逆（det = 1）但不归一化
chk-nrm-R₀ : nrm? R₀ ≡ true
chk-nrm-R₀ = refl

chk-nrm-R₂ : nrm? R₂ ≡ false
chk-nrm-R₂ = refl

chk-det-R₀ : det₃ R₀ ≡ T₂
chk-det-R₀ = refl

chk-det-R₂ : det₃ R₂ ≡ T₁
chk-det-R₂ = refl

chk-det-R₀≠0 : det₃ R₀ ≢ T₀
chk-det-R₀≠0 = λ ()

-- 2·R₀ 与 R₀ 左乘给出同一个平面
chk-sameplane-act-R₂ : SamePlane (mm₃ R₀ I₃) (mm₃ R₀ R₀) (mm₃ R₂ I₃) (mm₃ R₂ R₀)
chk-sameplane-act-R₂ = samePlane-act-scale T₂ R₀ R₀ (λ ())

-- 如果 2·R₀ 也算归一化，nrm-scale→one 会给出 T₂ ≡ T₁；这个前提是假的（见 chk-nrm-R₂）
chk-nrm-scale-two : nrm? R₂ ≡ true → T₂ ≡ T₁
chk-nrm-scale-two = nrm-scale→one T₂ R₀ chk-nrm-R₀

-- 实例一：Y = Y′ = R₀，平面相同的前提两个方向都是恒等；结论逐位成立
chk-nrm-orbit-inj-R₀ : ∀ p q → R₀ p q ≡ R₀ p q
chk-nrm-orbit-inj-R₀ =
  nrm-orbit-inj R₀ R₀² chk-dist-R₀ (λ φ ψ → refl) R₀ R₀ chk-det-R₀≠0 chk-nrm-R₀ chk-nrm-R₀
    ((λ M m → m) , (λ M m → m))

-- 实例二：Y′ 写成 1·R₀，平面的前提走 samePlane-act-scale；结论由引理给出（逐位是 R₀ = 1·R₀）
R₁ : Mat₃
R₁ p q = T₁ ⊗ (R₀ p q)

chk-det-R₁≠0 : det₃ R₁ ≢ T₀
chk-det-R₁≠0 = λ ()

chk-nrm-R₁ : nrm? R₁ ≡ true
chk-nrm-R₁ = refl

chk-nrm-orbit-inj-R₁ : ∀ p q → R₀ p q ≡ R₁ p q
chk-nrm-orbit-inj-R₁ =
  nrm-orbit-inj R₀ R₀² chk-dist-R₀ (λ φ ψ → refl) R₀ R₁ chk-det-R₁≠0 chk-nrm-R₀ chk-nrm-R₁
    (samePlane-act-scale T₁ R₀ R₀ (λ ()))

-- 第④段第三小步（2026-12-16）：不同代表元给出的平面不在同一个轨道里（orbit-rep-inj），以及合起来的单射 orbit-inj。
--     结构证明，没有新的枚举：Z = Y′⁻¹·Y 给出 Z·span{I, r} = span{I, r′}；Z 与 Z·r 都在 span{I, r′} 里、Z ≠ 0，
--     于是 Z 在 span{r′ , r′²} 里有逆，r 随之落在 span{r′ , r′²} 里，与 copies-sep 矛盾。
--     负控制 neg/NegPlaneOrbitsNeedsDet.agda（去掉「Y′ 可逆」：Y = Y′ = 零矩阵时对任何 k、k′ 前提都成立，
--     结论却是 0 = 1）被内核报否，恰好一个 [UnequalTerms]。
--     Python 读数：probe-27-bridge/planes_route.py 的 P3（全枚举：(k, Y) 给出的平面两两不同，共 808,704 个）。

-- 引用
chk-pull-same = pull-same

chk-inPl→InSpan = inPl→InSpan

chk-orbit-rep-inj = orbit-rep-inj

chk-orbit-inj = orbit-inj

-- 实例：k = k′ = 0，Y = Y′ = R₀（可逆、归一化），平面前提两个方向都是恒等。
--   k 的分量由内核算出是 refl（判等走 yes 分支）；Y 的分量是一条很长的等式链，按定义归约不成 refl，
--   所以只做类型层的实例
same-act-R₀ : SamePlane (mm₃ R₀ I₃) (mm₃ R₀ (repOf fzero)) (mm₃ R₀ I₃) (mm₃ R₀ (repOf fzero))
same-act-R₀ = (λ M m → m) , (λ M m → m)

chk-orbit-inj-R₀-k : proj₁ (orbit-inj R₀ R₀ fzero fzero chk-det-R₀≠0 chk-nrm-R₀ chk-nrm-R₀ same-act-R₀) ≡ refl
chk-orbit-inj-R₀-k = refl

chk-orbit-inj-R₀-Y : ∀ p q → R₀ p q ≡ R₀ p q
chk-orbit-inj-R₀-Y = proj₂ (orbit-inj R₀ R₀ fzero fzero chk-det-R₀≠0 chk-nrm-R₀ chk-nrm-R₀ same-act-R₀)

-- 第④段第四小步的第一块（2026-12-16）：同一份里过 I 的平面——显式的 Z（代数核心，copy-ZR）。
--     R = repOf 0 = R₀，N = R₀ + R₀²，Z = x′·I + N（这里 x′ 被内核算成 T₀）；Z·R₀ = a·I + b·N（a = b = T₂）。
--     数值取自 probe-27-bridge/copy_orbits.py。
--     负控制 neg/NegPlaneOrbitsCopyZRa.agda（把 a 写成 T₀：Z·R₀ 的 (0 , 0) 位被算成 T₁，
--     而 0·I + 2·N 的 (0 , 0) 位是 T₂）被内核报否，恰好一个 [UnequalTerms]。

-- 引用
chk-ZR-eq = ZR-eq

chk-copy-ZR = copy-ZR

-- 实例：k = 0、(y , z) = (1 , 1)。N = R₀ + R₀²，Z 的 I 分量 x′ = 1 + c₂ − c₁ 被内核算成 T₀
N₀₁ : Mat₃
N₀₁ = span-par R₀ R₀² (T₀ , T₁ , T₁)

chk-copy-ZR-00 : mm₃ (lin₂ T₀ T₁ I₃ N₀₁) R₀ fzero fzero ≡ T₁
chk-copy-ZR-00 = copy-ZR fzero T₁ T₁ fzero fzero

chk-copy-ZR-10 : mm₃ (lin₂ T₀ T₁ I₃ N₀₁) R₀ (fsuc fzero) fzero ≡ T₂
chk-copy-ZR-10 = copy-ZR fzero T₁ T₁ (fsuc fzero) fzero

chk-copy-ZR-22 : mm₃ (lin₂ T₀ T₁ I₃ N₀₁) R₀ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) ≡ T₀
chk-copy-ZR-22 = copy-ZR fzero T₁ T₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero))

-- 25. 归一化可逆矩阵的计数（2026-12-17）：Logic.NrmCount27——内核对 3⁹ 个矩阵逐项归约，恰 5,616 个。
--     负控制 neg/NegNrmCount5617.agda（把计数写成 5,617）被内核报否，恰好一个 [UnequalTerms]。
--     边界：nrmCount·2 与 copies·nrmCount 只是算术；「每个纯量陪集里恰一个归一化」只有 Python 读数，
--     copies·nrmCount 不是好平面的计数定理。

-- 引用
chk-nrmCount-5616 = nrmCount-5616

chk-nrmCount·2 = nrmCount·2

chk-copies·nrmCount = copies·nrmCount

chk-nrmInv?-coords = nrmInv?-coords

chk-nrm?ᶜ-mk = nrm?ᶜ-mk

-- 例子：R₀ = mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀ 可逆（det = T₂）且归一化；2·R₀ 可逆但不归一化
chk-nrmInv-R₀ : nrmInv? T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀ ≡ true
chk-nrmInv-R₀ = refl

chk-nrmInv-R₂ : nrmInv? T₀ T₀ T₂ T₀ T₂ T₂ T₂ T₂ T₀ ≡ false
chk-nrmInv-R₂ = refl

-- 26. 同轨道引理（2026-12-17）：Logic.PlaneSameOrbit27——同一份 F₂₇ 里过 I 的平面在同一个轨道里。
--     负控制三份：neg/NegSameOrbitTamperZ（Z 的 I 分量加 1）、neg/NegSameOrbitTamperBasis（基变换公式里 α 的 s、t 对调）、
--     neg/NegSameOrbitHalfShift（对角线平移漏掉一位），都被内核报否，各恰好一个 [UnequalTerms]。
--     写这一节时的边界：满射不在这一节——「任意好平面 = Y·span{I, N} 且 N 落在表里某一份」当时还没有接上。
--     （同日第 27 节已接上：Logic.PlaneSurj27.orbit-surj。）

-- 引用
chk-noEig-diag = noEig-diag

chk-no-eigᵐ-shear = no-eigᵐ-shear

chk-no-eigᵐ→GoodPair = no-eigᵐ→GoodPair

chk-basis-eq = basis-eq

chk-d≠0 = d≠0

chk-same-orbit-gen = same-orbit-gen

chk-same-orbit = same-orbit

-- 实例 1：k = 0、(x , y , z) = (0 , 1 , 1)。前提「N 无特征值」由内核判定；
--           给出的 Z 是 x′·I + N（x′ 被内核算成 T₀）：(0 , 0) 位 T₁、(1 , 1) 位 T₀
chk-same-orbit-011 :
  Σ Mat₃ (λ Z → det₃ Z ≢ T₀ × SamePlane Z (mm₃ Z (repOf fzero)) I₃ (span-par (repOf fzero) (repOf² fzero) (T₀ , T₁ , T₁)))
chk-same-orbit-011 = same-orbit fzero T₀ T₁ T₁ refl

chk-Z-011-00 : proj₁ chk-same-orbit-011 fzero fzero ≡ T₁
chk-Z-011-00 = refl

chk-Z-011-11 : proj₁ chk-same-orbit-011 (fsuc fzero) (fsuc fzero) ≡ T₀
chk-Z-011-11 = refl

-- 实例 2：带 x 的 (1 , 1 , 1)：x 不影响平面，给出的 Z 与实例 1 相同
chk-same-orbit-111 :
  Σ Mat₃ (λ Z → det₃ Z ≢ T₀ × SamePlane Z (mm₃ Z (repOf fzero)) I₃ (span-par (repOf fzero) (repOf² fzero) (T₁ , T₁ , T₁)))
chk-same-orbit-111 = same-orbit fzero T₁ T₁ T₁ refl

chk-Z-111 : proj₁ chk-same-orbit-111 fzero fzero ≡ T₁
chk-Z-111 = refl

-- 实例 3：z = 0（y = 1）：取 Z = I
chk-same-orbit-110 :
  Σ Mat₃ (λ Z → det₃ Z ≢ T₀ × SamePlane Z (mm₃ Z (repOf fzero)) I₃ (span-par (repOf fzero) (repOf² fzero) (T₀ , T₁ , T₀)))
chk-same-orbit-110 = same-orbit fzero T₀ T₁ T₀ refl

chk-Z-110 : ∀ p q → proj₁ chk-same-orbit-110 p q ≡ I₃ p q
chk-Z-110 p q = refl

-- 27. 满射（2026-12-17）：Logic.PlaneSurj27——每一个全可逆的二维平面都是某个 Y·span{I, repOf k}，
--     Y 可逆、归一化，k 在表里（★★ orbit-surj）。路线：平面的第一个生成元可逆（GoodPair-U-inv）、
--     过 U 的平面 = U·span{I, r}（through-X-ex）、r 落在表里某一份（good-in-copy）、同轨道引理（same-orbit）、
--     左乘复合成 W = U·Z、按 W 的首个非零分量归一化（nrm?-scale、det₃-scale、samePlane-act-scale）。
--     负控制：neg/NegSurjTamperY（把归一化去掉：说 Y 就是 Y₀）、neg/NegSurjWrongK（把所在的那一份说错）。
--     边界：这里只说「存在 k 与 Y」。k、Y 的唯一性是 Logic.PlaneOrbits27.orbit-inj。
--     （同日第 28 节已把两件事合成双射并给出规范坐标的计数：Logic.PlaneBij27。）

-- 引用
chk-GoodPair-U-inv = GoodPair-U-inv
chk-good-00→noEig = good-00→noEig
chk-good-in-copy = good-in-copy
chk-det≠0→fnz≠0 = det≠0→fnz≠0
chk-nrm?-scale = nrm?-scale
chk-det₃-scale = det₃-scale
chk-orbit-surj = orbit-surj

-- 实例 A：平面由 (Y₀ , Y₀·R₀) 生成，Y₀ = mk T₂ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₁——可逆、没有归一化（首个非零分量是 T₂）。
--           GoodPair 由内核逐个判定（9 组系数里只有 (0 , 0) 使行列式为零）；
--           内核算出 k = 0、Y = 2·Y₀（(0 , 0) 位 T₁、(1 , 1) 位 T₂）、nrm? Y 为 true
surj-Y₀ : Mat₃
surj-Y₀ = mk T₂ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₁

surj-U surj-V : Mat₃
surj-U = surj-Y₀
surj-V = mm₃ surj-Y₀ (repOf fzero)

surj-good-A : GoodPair surj-U surj-V
surj-good-A T₀ T₀ hz = refl , refl
surj-good-A T₀ T₁ ()
surj-good-A T₀ T₂ ()
surj-good-A T₁ T₀ ()
surj-good-A T₁ T₁ ()
surj-good-A T₁ T₂ ()
surj-good-A T₂ T₀ ()
surj-good-A T₂ T₁ ()
surj-good-A T₂ T₂ ()

surj-A = orbit-surj surj-U surj-V surj-good-A

chk-surj-A-k : proj₁ (proj₁ surj-A) ≡ fzero
chk-surj-A-k = refl

chk-surj-A-Y00 : proj₂ (proj₁ surj-A) fzero fzero ≡ T₁
chk-surj-A-Y00 = refl

chk-surj-A-Y11 : proj₂ (proj₁ surj-A) (fsuc fzero) (fsuc fzero) ≡ T₂
chk-surj-A-Y11 = refl

chk-surj-A-nrm : nrm? (proj₂ (proj₁ surj-A)) ≡ true
chk-surj-A-nrm = refl

-- 实例 B：基是 (I , R₀ + R₀²)（就是第 26 节实例 1 的 N）。内核算出 k = 0、
--           Y = (1 , 1 , 1 , 1 , 0 , 2 , 1 , 2 , 2)：(0 , 0) 位 T₁、(1 , 1) 位 T₀、(1 , 2) 位 T₂
surj-N : Mat₃
surj-N = span-par (repOf fzero) (repOf² fzero) (T₀ , T₁ , T₁)

surj-good-B : GoodPair I₃ surj-N
surj-good-B T₀ T₀ hz = refl , refl
surj-good-B T₀ T₁ ()
surj-good-B T₀ T₂ ()
surj-good-B T₁ T₀ ()
surj-good-B T₁ T₁ ()
surj-good-B T₁ T₂ ()
surj-good-B T₂ T₀ ()
surj-good-B T₂ T₁ ()
surj-good-B T₂ T₂ ()

surj-B = orbit-surj I₃ surj-N surj-good-B

chk-surj-B-k : proj₁ (proj₁ surj-B) ≡ fzero
chk-surj-B-k = refl

chk-surj-B-Y11 : proj₂ (proj₁ surj-B) (fsuc fzero) (fsuc fzero) ≡ T₀
chk-surj-B-Y11 = refl

chk-surj-B-Y12 : proj₂ (proj₁ surj-B) (fsuc fzero) (fsuc (fsuc fzero)) ≡ T₂
chk-surj-B-Y12 = refl

-- 实例 C：换一份（repOf 1）。内核算出 k = 1，Y 仍是 2·Y₀
surj-W₁ : Mat₃
surj-W₁ = mm₃ surj-Y₀ (repOf (fsuc fzero))

surj-good-C : GoodPair surj-Y₀ surj-W₁
surj-good-C T₀ T₀ hz = refl , refl
surj-good-C T₀ T₁ ()
surj-good-C T₀ T₂ ()
surj-good-C T₁ T₀ ()
surj-good-C T₁ T₁ ()
surj-good-C T₁ T₂ ()
surj-good-C T₂ T₀ ()
surj-good-C T₂ T₁ ()
surj-good-C T₂ T₂ ()

surj-C = orbit-surj surj-Y₀ surj-W₁ surj-good-C

chk-surj-C-k : proj₁ (proj₁ surj-C) ≡ fsuc fzero
chk-surj-C-k = refl

chk-surj-C-Y00 : proj₂ (proj₁ surj-C) fzero fzero ≡ T₁
chk-surj-C-Y00 = refl

-- 28. 双射（2026-12-17）：Logic.PlaneBij27——规范坐标 (k , Y)（k 在表里，Y 归一化且可逆）↔ 全可逆的二维平面
--     （按 SamePlane 分类；same-plane 是等价关系：same-plane-refl / -sym / -trans）。
--     ★★ canon-plane-bij（ClassBij：盖住 = 第 27 节的满射经 surj→canon 整理成规范坐标，
--     分离 = Logic.PlaneOrbits27.orbit-inj），★★ canon-count（规范坐标的个数 sumConst copies nrmCount ≡ 808,704）、
--     ★★ canon-count-144·5616（= 144 × 5,616，读数代入走带变量的 sumConst-readings）。
--     负控制：neg/NegBijZeroImage（零矩阵也被当成规范坐标：说 0·I 的行列式是 1）、
--     neg/NegBijSumConst（144 个 2 的和写成 289）、neg/NegBijCountTamper（规范坐标的个数写成 808,703）。
--     边界：「平面的个数」是对规范坐标数出来的，靠 canon-plane-bij 读成 SamePlane 等价类的个数；
--     144 × 5,616 是算术，copies = 144、nrmCount = 5,616 是 F27Copies / NrmCount27 的全枚举。
--     实例数值出自 engineering/kernel_checks/probe-27-bridge/bij_precheck.py（B1–B4）。

-- 引用
chk-image-good = image-good
chk-same-plane-refl = same-plane-refl
chk-same-plane-sym = same-plane-sym
chk-same-plane-trans = same-plane-trans
chk-surj→canon = surj→canon
chk-canon-plane-bij = canon-plane-bij
chk-sumConst-times = sumConst-times
chk-sumConst-readings = sumConst-readings
chk-canon-count-144·5616 = canon-count-144·5616
chk-canon-count = canon-count

-- 实例：同一个平面的两组生成元——(Y₀ , Y₀·R₀) 与整体乘 2 的 (2·Y₀ , 2·Y₀·R₀)。
--           盖住在两种写法上给出的规范坐标相同：k = 0，Y 的 (0 , 0) 位 T₁
bij-U bij-V : Mat₃
bij-U p q = T₂ ⊗ (surj-U p q)
bij-V p q = T₂ ⊗ (surj-V p q)

bij-good-A′ : GoodPair bij-U bij-V
bij-good-A′ T₀ T₀ hz = refl , refl
bij-good-A′ T₀ T₁ ()
bij-good-A′ T₀ T₂ ()
bij-good-A′ T₁ T₀ ()
bij-good-A′ T₁ T₁ ()
bij-good-A′ T₁ T₂ ()
bij-good-A′ T₂ T₀ ()
bij-good-A′ T₂ T₁ ()
bij-good-A′ T₂ T₂ ()

bij-A bij-A′ : GoodPlane
bij-A = surj-U , surj-V , surj-good-A
bij-A′ = bij-U , bij-V , bij-good-A′

bij-cA = ClassBij.covers canon-plane-bij bij-A
bij-cA′ = ClassBij.covers canon-plane-bij bij-A′

chk-bij-A-k : proj₁ (proj₁ (proj₁ bij-cA)) ≡ fzero
chk-bij-A-k = refl

chk-bij-A′-k : proj₁ (proj₁ (proj₁ bij-cA′)) ≡ fzero
chk-bij-A′-k = refl

chk-bij-A-Y00 : proj₂ (proj₁ (proj₁ bij-cA)) fzero fzero ≡ T₁
chk-bij-A-Y00 = refl

chk-bij-A′-Y00 : proj₂ (proj₁ (proj₁ bij-cA′)) fzero fzero ≡ T₁
chk-bij-A′-Y00 = refl

-- 像：规范坐标 (0 , Y) 的像是 span{Y·I , Y·repOf 0}，第一个生成元就是 Y——(0 , 0) 位 T₁
chk-bij-A-img00 : proj₁ (ClassBij.to canon-plane-bij (proj₁ bij-cA)) fzero fzero ≡ T₁
chk-bij-A-img00 = refl

-- 实例 A′ 的 Y = 2·Y₀ 已经归一化：像的第一个生成元 (1 , 1) 位是 T₂
chk-bij-A′-img11 : proj₁ (ClassBij.to canon-plane-bij (proj₁ bij-cA′)) (fsuc fzero) (fsuc fzero) ≡ T₂
chk-bij-A′-img11 = refl
