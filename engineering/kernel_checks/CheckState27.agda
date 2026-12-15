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
         rel27-zero; rel27-full; rel27-zero-not; rel27-full-holds;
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
