{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-method-chain/gen_method_chain.py 生成（--write-check）。
-- 方法论依赖链（Frobenius 迭代 → 迹递推 → 判别式匹配 → witness → 边界 → 本征值幂的推广; 另有两座接 M1 的桥）九个模块的检查件（2026-12-20）。
-- 做三件事: ① 九个模块的顶层签名逐字重述, 右值是库内的证明; ② 闭读数——数由生成器的 Python 镜像算出;
--          ③ 闭包见证。每条负对照（probe-method-chain/neg/）在 §Readings 里有一个能编译的对应条目。
-- 这是索引 / 回归件, 不是验证工具: 类型重述只说明库里有这个类型的项, 不说明它「应该」成立。
-- 判据的权威顺序: 类型检查器 > proof_dag 台账 > 本检查件。

module CheckMethodChain where

--------------------------------------------------------------------------------
-- §A Sovereign.Algebra.FieldTower.FrobeniusIter（类型逐字取自库内源文件）
--------------------------------------------------------------------------------
module Sig-FrobIter where
  open import Data.Nat using (ℕ; zero; suc; _+_; _^_)
  import Data.Nat.Properties as ℕp
  open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; module ≡-Reasoning)
  open ≡-Reasoning
  import Sovereign.Algebra.FieldTower.GF27 as G27
  import Sovereign.Algebra.FieldTower.GF9 as G9
  open import Sovereign.Algebra.FieldTower.FrobeniusIter

  pow27′ : G27.GF27 → ℕ → G27.GF27
  pow27′ = pow27

  pow27-add′ : ∀ x m n → pow27 x (m + n) ≡ pow27 x m G27.*gf27 pow27 x n
  pow27-add′ = pow27-add

  frobIter′ : ℕ → G27.GF27 → G27.GF27
  frobIter′ = frobIter

  frobIter-char′ : ∀ n x → frobIter n x ≡ pow27 x (3 ^ n)
  frobIter-char′ = frobIter-char

  frobIter-add′ : ∀ n x y → frobIter n (x G27.+gf27 y) ≡ frobIter n x G27.+gf27 frobIter n y
  frobIter-add′ = frobIter-add

  frobIter-mul′ : ∀ n x y → frobIter n (x G27.*gf27 y) ≡ frobIter n x G27.*gf27 frobIter n y
  frobIter-mul′ = frobIter-mul

  frobIter-comp′ : ∀ m n x → frobIter (m + n) x ≡ frobIter m (frobIter n x)
  frobIter-comp′ = frobIter-comp

  frobIter-period′ : ∀ n x → frobIter (suc (suc (suc n))) x ≡ frobIter n x
  frobIter-period′ = frobIter-period

  frobIter-period-add′ : ∀ n x → frobIter (n + 3) x ≡ frobIter n x
  frobIter-period-add′ = frobIter-period-add

  frobIter-order-1′ : frobIter 1 G27.alpha ≢ G27.alpha
  frobIter-order-1′ = frobIter-order-1

  frobIter-order-2′ : frobIter 2 G27.alpha ≢ G27.alpha
  frobIter-order-2′ = frobIter-order-2

  frobIter9′ : ℕ → G9.GF9 → G9.GF9
  frobIter9′ = frobIter9

  gf9-pow-add′ : ∀ x m n → G9.gf9-pow x (m + n) ≡ G9.gf9-pow x m G9.*gf9 G9.gf9-pow x n
  gf9-pow-add′ = gf9-pow-add

  frobIter9-char′ : ∀ n x → frobIter9 n x ≡ G9.gf9-pow x (3 ^ n)
  frobIter9-char′ = frobIter9-char

  frobIter9-add′ : ∀ n x y → frobIter9 n (x G9.+gf9 y) ≡ frobIter9 n x G9.+gf9 frobIter9 n y
  frobIter9-add′ = frobIter9-add

  frobIter9-mul′ : ∀ n x y → frobIter9 n (x G9.*gf9 y) ≡ frobIter9 n x G9.*gf9 frobIter9 n y
  frobIter9-mul′ = frobIter9-mul

  frobIter9-comp′ : ∀ m n x → frobIter9 (m + n) x ≡ frobIter9 m (frobIter9 n x)
  frobIter9-comp′ = frobIter9-comp

  frobIter9-period′ : ∀ n x → frobIter9 (suc (suc n)) x ≡ frobIter9 n x
  frobIter9-period′ = frobIter9-period

  frobIter9-period-add′ : ∀ n x → frobIter9 (n + 2) x ≡ frobIter9 n x
  frobIter9-period-add′ = frobIter9-period-add

  frobIter9-order-1′ : frobIter9 1 G9.alpha ≢ G9.alpha
  frobIter9-order-1′ = frobIter9-order-1

--------------------------------------------------------------------------------
-- §A Sovereign.Algebra.RingTheory.NewtonIdentity（类型逐字取自库内源文件）
--------------------------------------------------------------------------------
module Sig-NewtonId where
  open import Algebra.Bundles using (CommutativeRing)
  open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
  import Data.Nat.Properties as ℕp
  open import Data.Integer.Properties using () renaming (+-*-commutativeRing to ℤ-comring)
  open import Level using (0ℓ)
  open import Relation.Binary.PropositionalEquality using (_≡_)
  import Relation.Binary.PropositionalEquality as ≡
  import Relation.Binary.Reasoning.Setoid as ≈-Reasoning
  open import Data.Integer using (ℤ; _+_; _-_; _*_)
  open import Sovereign.Algebra.RingTheory.NewtonIdentity

  powℤ′ : ℕ → ℤ → ℤ
  powℤ′ = powℤ

  traceSumℤ′ : ℤ → ℤ → ℕ → ℤ
  traceSumℤ′ = traceSumℤ

  traceRecℤ′ : ℤ → ℤ → ℕ → ℤ
  traceRecℤ′ = traceRecℤ

  newton-rec′ : ∀ α β n → traceSumℤ α β (n +ℕ 2) ≡ (α + β) * traceSumℤ α β (suc n) - (α * β) * traceSumℤ α β n
  newton-rec′ = newton-rec

  traceRecℤ-sound′ : ∀ α β n → traceRecℤ α β n ≡ traceSumℤ α β (suc n)
  traceRecℤ-sound′ = traceRecℤ-sound

--------------------------------------------------------------------------------
-- §A Sovereign.Algebra.RingTheory.DiscriminantMatch（类型逐字取自库内源文件）
--------------------------------------------------------------------------------
module Sig-DiscMatch where
  open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n; s≤s)
  import Data.Nat.Properties as ℕp
  open import Data.Integer using (ℤ; +_; -[1+_])
  import Data.Integer as ℤm
  import Data.Integer.Properties as ℤp
  import Data.Sign as Sign
  open import Data.Empty using (⊥; ⊥-elim)
  open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
  open import Level using (0ℓ)
  open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; isEquivalence; module ≡-Reasoning)
  open ≡-Reasoning
  open import Relation.Nullary using (Dec; yes; no)
  import Algebra.Bundles
  open Algebra.Bundles using (CommutativeRing)
  import Algebra.Solver.Ring.Simple as Solver
  import Algebra.Solver.Ring.AlmostCommutativeRing as ACR
  open import Sovereign.Foundation.Eisenstein using ( Eisenstein; eis; 0ᵉ; 1ᵉ; _+ᵉ_; _*ᵉ_; -ᵉ_; normᵉ ; +ᵉ-comm; +ᵉ-assoc; +ᵉ-identityˡ; +ᵉ-identityʳ; +ᵉ-inverseˡ; +ᵉ-inverseʳ ; *ᵉ-comm; *ᵉ-assoc; *ᵉ-identityˡ; *ᵉ-identityʳ; *ᵉ-distribˡ; *ᵉ-distribʳ )
  import Data.Nat.Solver as ℕS
  open ℕS.+-*-Solver using (_:=_; _:+_; _:*_) renaming (con to conₙ; solve to solveₙ)
  import Data.Integer.Solver as ℤS
  open ℤS.+-*-Solver renaming (_:=_ to _:=ℓ_; _:+_ to _:+ℓ_; _:*_ to _:*ℓ_; _:-_ to _:-ℓ_; :-_ to :-ℓ_; con to conᶻ; solve to solveℓ)
  open import Sovereign.Algebra.RingTheory.DiscriminantMatch

  t-s-same-parity′ : ∀ (t s q : ℕ) → t * t + 3 * (s * s) ≡ 4 * q → Even (t + s)
  t-s-same-parity′ = t-s-same-parity

  discrm′ : ℤ → ℤ → ℤ
  discrm′ = discrm

  disc-match→′ : ∀ t s q → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* q → discrm t q ≡ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))
  disc-match→′ = disc-match→

  disc-match←′ : ∀ t s q → discrm t q ≡ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s)) → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* q
  disc-match←′ = disc-match←

  four-norm′ : ∀ x → (ℤm.+ 4) ℤm.* normᵉ x ≡ traceᵉ x ℤm.* traceᵉ x ℤm.+ (ℤm.+ 3) ℤm.* (imᵉ x ℤm.* imᵉ x)
  four-norm′ = four-norm

  disc-not-match-q9′ : ∀ s → discrm (ℤm.+ 0) (ℤm.+ 9) ≢ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))
  disc-not-match-q9′ = disc-not-match-q9

  discrm-to-Zomega′ : ∀ u v → discrm ((ℤm.+ 2) ℤm.* u ℤm.- v) (normᵉ (eis u v)) ≡ ℤm.- ((ℤm.+ 3) ℤm.* (v ℤm.* v))
  discrm-to-Zomega′ = discrm-to-Zomega

  pair-to-Zomega′ : ∀ t s h → t ℤm.+ s ≡ (ℤm.+ 2) ℤm.* h → ∃ λ u → ∃ λ v → (t ≡ (ℤm.+ 2) ℤm.* u ℤm.- v) × (s ≡ v)
  pair-to-Zomega′ = pair-to-Zomega

  disc-to-Zomega′ : ∀ t s q h → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* q → t ℤm.+ s ≡ (ℤm.+ 2) ℤm.* h → (normᵉ (eis h s) ≡ q) × (traceᵉ (eis h s) ≡ t) × (imᵉ (eis h s) ≡ s)
  disc-to-Zomega′ = disc-to-Zomega

--------------------------------------------------------------------------------
-- §A Sovereign.Application.Problems.RH.WitnessViaFrobenius（类型逐字取自库内源文件）
--------------------------------------------------------------------------------
module Sig-WitnessViaFrob where
  open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
  import Data.Nat.Properties as ℕp
  open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ)
  import Data.Integer as ℤm
  import Data.Integer.Properties as ℤp
  open import Data.Product using (_×_; _,_; ∃; ∃₂; proj₁; proj₂)
  open import Data.Sum using (_⊎_; inj₁; inj₂)
  open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
  open ≡-Reasoning
  open import Sovereign.Foundation.Eisenstein using ( Eisenstein; eis; 0ᵉ; 1ᵉ; _+ᵉ_; _*ᵉ_; -ᵉ_; conjᵉ; normᵉ ; norm-form; norm-mul; conjᵉ-mul; mul-real; *ᵉ-identityˡ; *ᵉ-assoc )
  open import Sovereign.Algebra.RingTheory.NewtonIdentity using (powℤ; traceRecℤ; traceRecℤ-sound; module Newton)
  open import Sovereign.Algebra.RingTheory.DiscriminantMatch using (traceᵉ; imᵉ; four-norm; eis-comring; neg*neg)
  open import Sovereign.Application.Problems.BSD.BSD_L3 using (t-rec)
  open import Sovereign.Application.Problems.RH.NoNormT0Even using (module NoNormPrelude)
  open NoNormPrelude using (pow3; dub; dub-suc)
  open import Sovereign.Application.Problems.RH.Witness using (wt; ws; Sat; wt-dub; ws-dub; wt-suc-dub; ws-suc-dub)
  open import Sovereign.Application.Problems.RH.WeilRigidity using ( alpha-E1; alpha-E2; alpha-E6; alpha-E2-9; t1-E1; t1-E2; t1-E6; t2-E2; q3 ; trace-sum-E1; trace-sum-E2; trace-sum-E6; trace-sum-E2-9 ; norm-product-E1; norm-product-E2; norm-product-E6; norm-product-E2-9 )
  import Data.Integer.Solver as ℤS
  open ℤS.+-*-Solver renaming (_:=_ to _:=ℓ_; _:+_ to _:+ℓ_; _:*_ to _:*ℓ_; _:-_ to _:-ℓ_; :-_ to :-ℓ_; con to conᶻ; solve to solveℓ)
  open import Sovereign.Application.Problems.RH.WitnessViaFrobenius

  powᵉ′ : ℕ → Eisenstein → Eisenstein
  powᵉ′ = powᵉ

  powᵉ-add′ : ∀ m n x → powᵉ (m + n) x ≡ powᵉ m x *ᵉ powᵉ n x
  powᵉ-add′ = powᵉ-add

  conj-pow′ : ∀ n x → powᵉ n (conjᵉ x) ≡ conjᵉ (powᵉ n x)
  conj-pow′ = conj-pow

  norm-pow′ : ∀ n x → normᵉ (powᵉ n x) ≡ powℤ n (normᵉ x)
  norm-pow′ = norm-pow

  frobα′ : Eisenstein
  frobα′ = frobα

  pow-even′ : ∀ k → powᵉ (dub k) frobα ≡ eis (alt k ℤm.* wvf-P k) 0ℤ
  pow-even′ = pow-even

  pow-odd′ : ∀ k → powᵉ (suc (dub k)) frobα ≡ eis (alt k ℤm.* wvf-P k) (alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k))
  pow-odd′ = pow-odd

  norm-alphaPow′ : ∀ n → normᵉ (powᵉ n frobα) ≡ ℤm.+ (pow3 n)
  norm-alphaPow′ = norm-alphaPow

  witnessFromAlpha′ : ∀ n α → normᵉ α ≡ ℤm.+ (pow3 n) → ∃₂ λ t s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 n)
  witnessFromAlpha′ = witnessFromAlpha

  t-rec≡traceRecℤ′ : ∀ α β n → t-rec (α ℤm.* β) (α ℤm.+ β) n ≡ traceRecℤ α β n
  t-rec≡traceRecℤ′ = t-rec≡traceRecℤ

  t-rec-as-trace′ : ∀ α β n → t-rec (α ℤm.* β) (α ℤm.+ β) n ≡ powℤ (suc n) α ℤm.+ powℤ (suc n) β
  t-rec-as-trace′ = t-rec-as-trace

  trace-sum-eq′ : ∀ x → x +ᵉ conjᵉ x ≡ wvf-re (traceᵉ x)
  trace-sum-eq′ = trace-sum-eq

  wvf-t-rec-re′ : ∀ α n → wvf-re (t-rec (normᵉ α) (traceᵉ α) n) ≡ traceRecᵉ α n
  wvf-t-rec-re′ = wvf-t-rec-re

  trace-pow′ : ∀ α n → wvf-re (t-rec (normᵉ α) (traceᵉ α) n) ≡ wvf-re (traceᵉ (powᵉ (suc n) α))
  trace-pow′ = trace-pow

  t-rec-frobα′ : ∀ n → t-rec (ℤm.+ 3) (ℤm.+ 0) n ≡ traceᵉ (powᵉ (suc n) frobα)
  t-rec-frobα′ = t-rec-frobα

  witness-is-Frobenius-power′ : ∀ n → wt n ≡ ℤm.∣ traceᵉ (powᵉ n frobα) ∣ × ws n ≡ ℤm.∣ imᵉ (powᵉ n frobα) ∣
  witness-is-Frobenius-power′ = witness-is-Frobenius-power

  witnessFromAlpha-matches-t-rec′ : ∀ n → wt (suc n) ≡ ℤm.∣ t-rec (ℤm.+ 3) (ℤm.+ 0) n ∣
  witnessFromAlpha-matches-t-rec′ = witnessFromAlpha-matches-t-rec

  witness-sat-via-Frobenius′ : ∀ n → Sat n
  witness-sat-via-Frobenius′ = witness-sat-via-Frobenius

  weil-norm-from-alpha′ : ∀ n α t s → normᵉ α ≡ ℤm.+ (pow3 n) → traceᵉ α ≡ t → imᵉ α ≡ s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 n)
  weil-norm-from-alpha′ = weil-norm-from-alpha

--------------------------------------------------------------------------------
-- §A Sovereign.Application.Problems.RH.BoundaryFrobenius（类型逐字取自库内源文件）
--------------------------------------------------------------------------------
module Sig-BoundaryFrob where
  open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
  import Data.Nat.Properties as ℕp
  open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ)
  import Data.Integer as ℤm
  import Data.Integer.Properties as ℤp
  open import Relation.Nullary using (¬_)
  open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
  open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
  open ≡-Reasoning
  import Data.Nat.Solver as ℕS
  open ℕS.+-*-Solver using (_:=_; _:+_; _:*_) renaming (con to conₙ; solve to solveₙ)
  import Sovereign.Foundation.Eisenstein as E
  import Sovereign.Algebra.RingTheory.DiscriminantMatch as D
  import Sovereign.Application.Problems.RH.NoNormT0Even as N
  open N.NoNormPrelude using (pow3; dub; ¬tri-suc) renaming (_,_ to _,N_)
  open import Sovereign.Application.Problems.RH.BoundaryFrobenius

  toN′ : ℤ → N.ℤ
  toN′ = toN

  bridge′ : ∀ a b → b + a * suc b ≡ a + suc a * b
  bridge′ = bridge

  toN-mul′ : ∀ x y → toN (x ℤm.* y) ≡ toN x N.*ℤ toN y
  toN-mul′ = toN-mul

  no-t0even-ℤ′ : ∀ m s → (ℤm.+ 3) ℤm.* (s ℤm.* s) ≢ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 (suc (suc (dub m))))
  no-t0even-ℤ′ = no-t0even-ℤ

  disc-not-match-t0′ : ∀ m s → D.discrm ℤm.0ℤ (ℤm.+ (pow3 (suc (suc (dub m))))) ≢ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))
  disc-not-match-t0′ = disc-not-match-t0

  disc-not-match-q9-via-NoNorm′ : ∀ s → D.discrm ℤm.0ℤ (ℤm.+ 9) ≢ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))
  disc-not-match-q9-via-NoNorm′ = disc-not-match-q9-via-NoNorm

  trace-zero-key′ : ∀ π q → E.normᵉ π ≡ ℤm.+ q → D.traceᵉ π ≡ ℤm.0ℤ → (ℤm.+ 3) ℤm.* (D.imᵉ π ℤm.* D.imᵉ π) ≡ (ℤm.+ 4) ℤm.* ℤm.+ q
  trace-zero-key′ = trace-zero-key

  no-trace-zero-Zomega′ : ∀ m → ¬ ∃ λ π → (E.normᵉ π ≡ ℤm.+ (pow3 (suc (suc (dub m))))) × (D.traceᵉ π ≡ ℤm.0ℤ)
  no-trace-zero-Zomega′ = no-trace-zero-Zomega

  no-t0-n0-ℕ′ : ∀ n → 3 * (n * n) ≢ 4
  no-t0-n0-ℕ′ = no-t0-n0-ℕ

  no-t0-n0-ℤ′ : ∀ s → (ℤm.+ 3) ℤm.* (s ℤm.* s) ≢ ℤm.+ 4
  no-t0-n0-ℤ′ = no-t0-n0-ℤ

  no-trace-zero-n0′ : ¬ ∃ λ π → (E.normᵉ π ≡ ℤm.+ 1) × (D.traceᵉ π ≡ ℤm.0ℤ)
  no-trace-zero-n0′ = no-trace-zero-n0

--------------------------------------------------------------------------------
-- §A Sovereign.Application.Problems.RH.BoundarySquare（类型逐字取自库内源文件）
--------------------------------------------------------------------------------
module Sig-BoundarySq where
  open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
  import Data.Nat.Properties as ℕp
  open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ; -_; ≢-nonZero)
  import Data.Integer as ℤm
  import Data.Integer.Properties as ℤp
  open import Data.Empty using (⊥; ⊥-elim)
  open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
  open import Data.Sum using (_⊎_; inj₁; inj₂)
  open import Relation.Nullary using (¬_)
  open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
  open ≡-Reasoning
  import Data.Integer.Solver as ℤS
  open ℤS.+-*-Solver renaming (_:=_ to _:=ℓ_; _:+_ to _:+ℓ_; _:*_ to _:*ℓ_; _:-_ to _:-ℓ_; :-_ to :-ℓ_; con to conᶻ; solve to solveℓ)
  import Sovereign.Foundation.Eisenstein as E
  import Sovereign.Foundation.Gaussian as GI
  import Sovereign.Algebra.RingTheory.DiscriminantMatch as D
  import Sovereign.Application.Problems.RH.NoNormT0Even as N
  import Sovereign.Application.Problems.RH.NoNormT0General as G
  open N.NoNormPrelude using (pow3; dub; dub-suc)
  import Sovereign.Application.Problems.RH.WitnessViaFrobenius as M4
  import Sovereign.Application.Problems.RH.BoundaryFrobenius as M5
  open import Sovereign.Application.Problems.RH.BoundarySquare

  bsq-pow3-add′ : ∀ a b → pow3 (a + b) ≡ pow3 a * pow3 b
  bsq-pow3-add′ = bsq-pow3-add

  bsq-pow3-sq′ : ∀ k → pow3 (dub k) ≡ pow3 k * pow3 k
  bsq-pow3-sq′ = bsq-pow3-sq

  bsq-pow3-suc-aux′ : ∀ e v → pow3 e ≡ v → (∃ λ m → v ≡ suc m)
  bsq-pow3-suc-aux′ = bsq-pow3-suc-aux

  bsq-pow3-suc′ : ∀ e → ∃ λ m → pow3 e ≡ suc m
  bsq-pow3-suc′ = bsq-pow3-suc

  bsq-sum-zero′ : ∀ x y → x ℤm.+ y ≡ ℤm.0ℤ → x ≡ ℤm.- y
  bsq-sum-zero′ = bsq-sum-zero

  bsq-shift′ : ∀ x y z → x ℤm.- y ≡ z → x ≡ z ℤm.+ y
  bsq-shift′ = bsq-shift

  bsq-pos≢neg′ : ∀ x n → ℤm.+ x ≡ -[1+ n ] → ⊥
  bsq-pos≢neg′ = bsq-pos≢neg

  bsq-sq-neg′ : ∀ a n → a ℤm.* a ≡ -[1+ n ] → ⊥
  bsq-sq-neg′ = bsq-sq-neg

  bsq-zero-product′ : ∀ x y → x ℤm.* y ≡ ℤm.0ℤ → (x ≡ ℤm.0ℤ) ⊎ (y ≡ ℤm.0ℤ)
  bsq-zero-product′ = bsq-zero-product

  bsq-eis-inj′ : ∀ {a b c d} → E.eis a b ≡ E.eis c d → (a ≡ c) × (b ≡ d)
  bsq-eis-inj′ = bsq-eis-inj

  char-poly′ : ∀ x → x E.*ᵉ x E.+ᵉ E.eis (E.normᵉ x) E.0ℤ ≡ M4.wvf-re (D.traceᵉ x) E.*ᵉ x
  char-poly′ = char-poly

  trace-zero-square′ : ∀ x → D.traceᵉ x ≡ ℤm.0ℤ → x E.*ᵉ x ≡ E.eis (ℤm.- (E.normᵉ x)) E.0ℤ
  trace-zero-square′ = trace-zero-square

  bsq-im-identity′ : ∀ a b → a ℤm.* b ℤm.+ b ℤm.* a ℤm.- b ℤm.* b ≡ b ℤm.* ((ℤm.+ 2) ℤm.* a ℤm.- b)
  bsq-im-identity′ = bsq-im-identity

  bsq-norm-add′ : ∀ a b → E.normᵉ (E.eis a b) ℤm.+ (a ℤm.* a ℤm.- b ℤm.* b) ≡ a ℤm.* ((ℤm.+ 2) ℤm.* a ℤm.- b)
  bsq-norm-add′ = bsq-norm-add

  bsq-square-root-split′ : ∀ (a b P : ℤ) → (a ℤm.* a ℤm.- b ℤm.* b ≡ ℤm.- P) → (a ℤm.* b ℤm.+ b ℤm.* a ℤm.- b ℤm.* b ≡ ℤm.0ℤ) → (b ≡ ℤm.0ℤ × a ℤm.* a ≡ ℤm.- P) ⊎ (((ℤm.+ 2) ℤm.* a ℤm.- b ≡ ℤm.0ℤ) × E.normᵉ (E.eis a b) ≡ P)
  bsq-square-root-split′ = bsq-square-root-split

  no-square-in-Zomega′ : ∀ k → ¬ ∃ λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- (ℤm.+ (pow3 (dub k)))) E.0ℤ
  no-square-in-Zomega′ = no-square-in-Zomega

  square-in-Zomega-odd′ : ∀ k → ∃ λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- ((ℤm.+ 3) ℤm.* ℤm.+ (pow3 (dub k)))) E.0ℤ
  square-in-Zomega-odd′ = square-in-Zomega-odd

  square-in-Gaussian′ : ∀ k → ∃ λ ζ → ζ GI.*ᵢ ζ ≡ GI.gi (ℤm.- (ℤm.+ (pow3 (dub k)))) GI.z0
  square-in-Gaussian′ = square-in-Gaussian

--------------------------------------------------------------------------------
-- §A Sovereign.Application.Problems.RH.EigenPowerNorm（类型逐字取自库内源文件）
--------------------------------------------------------------------------------
module Sig-EigenPow where
  open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
  import Data.Nat.Properties as ℕp
  open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ)
  import Data.Integer as ℤm
  import Data.Integer.Properties as ℤp
  open import Data.Product using (∃₂; _,_)
  open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
  open ≡-Reasoning
  import Sovereign.Foundation.Eisenstein as E
  import Sovereign.Algebra.RingTheory.NewtonIdentity as N2
  import Sovereign.Algebra.RingTheory.DiscriminantMatch as D
  import Sovereign.Application.Problems.BSD.BSD_L3 as B
  import Sovereign.Application.Problems.RH.WeilRigidity as WR
  import Sovereign.Application.Problems.RH.NoNormT0Even as N
  open N.NoNormPrelude using (pow3; dub; dub-suc)
  import Sovereign.Application.Problems.RH.WitnessViaFrobenius as M4
  open import Sovereign.Application.Problems.RH.EigenPowerNorm

  ep-pow9′ : ∀ n → N2.powℤ n (ℤm.+ 9) ≡ ℤm.+ (pow3 (dub n))
  ep-pow9′ = ep-pow9

  ep-t-rec-trace′ : ∀ α n → B.t-rec (E.normᵉ α) (D.traceᵉ α) n ≡ D.traceᵉ (M4.powᵉ (suc n) α)
  ep-t-rec-trace′ = ep-t-rec-trace

  ep-t-rec-E2′ : ∀ n → B.t-rec (ℤm.+ 3) WR.t1-E2 n ≡ D.traceᵉ (M4.powᵉ (suc n) WR.alpha-E2)
  ep-t-rec-E2′ = ep-t-rec-E2

  ep-t-rec-E6′ : ∀ n → B.t-rec (ℤm.+ 3) WR.t1-E6 n ≡ D.traceᵉ (M4.powᵉ (suc n) WR.alpha-E6)
  ep-t-rec-E6′ = ep-t-rec-E6

  ep-t-rec-E2-9′ : ∀ n → B.t-rec (ℤm.+ 9) WR.t2-E2 n ≡ D.traceᵉ (M4.powᵉ (suc n) WR.alpha-E2-9)
  ep-t-rec-E2-9′ = ep-t-rec-E2-9

  ep-norm-pow3′ : ∀ α → E.normᵉ α ≡ ℤm.+ 3 → ∀ n → E.normᵉ (M4.powᵉ n α) ≡ ℤm.+ (pow3 n)
  ep-norm-pow3′ = ep-norm-pow3

  ep-norm-pow-E2′ : ∀ n → E.normᵉ (M4.powᵉ n WR.alpha-E2) ≡ ℤm.+ (pow3 n)
  ep-norm-pow-E2′ = ep-norm-pow-E2

  ep-norm-pow-E6′ : ∀ n → E.normᵉ (M4.powᵉ n WR.alpha-E6) ≡ ℤm.+ (pow3 n)
  ep-norm-pow-E6′ = ep-norm-pow-E6

  ep-norm-pow-E2-9′ : ∀ n → E.normᵉ (M4.powᵉ n WR.alpha-E2-9) ≡ ℤm.+ (pow3 (dub n))
  ep-norm-pow-E2-9′ = ep-norm-pow-E2-9

  ep-weil-norm-gen′ : ∀ α q t s → E.normᵉ α ≡ q → D.traceᵉ α ≡ t → D.imᵉ α ≡ s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* q
  ep-weil-norm-gen′ = ep-weil-norm-gen

  ep-witness-from-norm′ : ∀ α q → E.normᵉ α ≡ q → ∃₂ λ t s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* q
  ep-witness-from-norm′ = ep-witness-from-norm

  ep-weil-norm-E2′ : ∀ n t s → D.traceᵉ (M4.powᵉ n WR.alpha-E2) ≡ t → D.imᵉ (M4.powᵉ n WR.alpha-E2) ≡ s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 n)
  ep-weil-norm-E2′ = ep-weil-norm-E2

  ep-weil-norm-E6′ : ∀ n t s → D.traceᵉ (M4.powᵉ n WR.alpha-E6) ≡ t → D.imᵉ (M4.powᵉ n WR.alpha-E6) ≡ s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 n)
  ep-weil-norm-E6′ = ep-weil-norm-E6

  ep-weil-norm-E2-9′ : ∀ n t s → D.traceᵉ (M4.powᵉ n WR.alpha-E2-9) ≡ t → D.imᵉ (M4.powᵉ n WR.alpha-E2-9) ≡ s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 (dub n))
  ep-weil-norm-E2-9′ = ep-weil-norm-E2-9

  ep-alpha-E6-sq′ : WR.alpha-E6 E.*ᵉ WR.alpha-E6 ≡ WR.alpha-E2-9
  ep-alpha-E6-sq′ = ep-alpha-E6-sq

  ep-alpha-E6-cube′ : (WR.alpha-E6 E.*ᵉ WR.alpha-E6) E.*ᵉ WR.alpha-E6 ≡ E.eis (ℤm.+ 3) E.0ℤ E.*ᵉ WR.alpha-E1
  ep-alpha-E6-cube′ = ep-alpha-E6-cube

  ep-alpha-E2-sq-unit′ : WR.alpha-E2 E.*ᵉ WR.alpha-E2 E.*ᵉ E.eis E.0ℤ (ℤm.+ 1) ≡ WR.alpha-E2-9
  ep-alpha-E2-sq-unit′ = ep-alpha-E2-sq-unit

--------------------------------------------------------------------------------
-- §A Sovereign.Algebra.FieldTower.FrobIterC4（类型逐字取自库内源文件）
--------------------------------------------------------------------------------
module Sig-FrobIterC4 where
  open import Data.Nat using (ℕ; zero; suc; _+_)
  open import Data.Nat.Properties using (+-suc)
  open import Data.Fin using (Fin; zero; suc; toℕ)
  open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
  import Sovereign.Algebra.FieldTower.GF9 as G9
  import Sovereign.Algebra.FieldTower.FrobeniusIter as F
  import Sovereign.Algebra.GF9FrobeniusC4 as C4
  open import Sovereign.Algebra.FieldTower.FrobIterC4

  c4-alphaPow-pow′ : ∀ k → C4.alphaPow k ≡ G9.gf9-pow G9.alpha (toℕ k)
  c4-alphaPow-pow′ = c4-alphaPow-pow

  c4-even′ : ∀ m k → F.frobIter9 (m + m) (C4.alphaPow k) ≡ C4.alphaPow k
  c4-even′ = c4-even

  c4-odd′ : ∀ m k → F.frobIter9 (suc (m + m)) (C4.alphaPow k) ≡ C4.alphaPow (C4.inv4 k)
  c4-odd′ = c4-odd

  c4-sigma′ : ∀ k → F.frobIter9 (suc zero) (C4.alphaPow k) ≡ C4.alphaPow (C4.inv4 k)
  c4-sigma′ = c4-sigma

  c4-odd-inverse′ : ∀ m k → C4.alphaPow k G9.*gf9 F.frobIter9 (suc (m + m)) (C4.alphaPow k) ≡ G9.gf9-one
  c4-odd-inverse′ = c4-odd-inverse

  c4-even-square′ : ∀ m k → C4.alphaPow k G9.*gf9 F.frobIter9 (m + m) (C4.alphaPow k) ≡ C4.alphaPow k G9.*gf9 C4.alphaPow k
  c4-even-square′ = c4-even-square

--------------------------------------------------------------------------------
-- §A Sovereign.Logic.FrobIterBridge27（类型逐字取自库内源文件）
--------------------------------------------------------------------------------
module Sig-FrobIterB27 where
  open import Data.Nat using (ℕ; zero; suc; _+_)
  open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
  import Sovereign.Algebra.FieldTower.GF27 as G27
  import Sovereign.Algebra.FieldTower.FrobeniusIter as F
  import Sovereign.Logic.State27 as S
  import Sovereign.Logic.Transition27 as T
  import Sovereign.Logic.TransInv27 as TI
  open import Sovereign.Logic.FrobIterBridge27

  frob27-iter′ : ℕ → S.State27 → S.State27
  frob27-iter′ = frob27-iter

  frob27-iter-toGF′ : ∀ n s → S.st27-toGF (frob27-iter n s) ≡ F.frobIter n (S.st27-toGF s)
  frob27-iter-toGF′ = frob27-iter-toGF

  frob27-iter-add′ : ∀ m n s → frob27-iter (m + n) s ≡ frob27-iter m (frob27-iter n s)
  frob27-iter-add′ = frob27-iter-add

  frob27-iter-period′ : ∀ n s → frob27-iter (n + 3) s ≡ frob27-iter n s
  frob27-iter-period′ = frob27-iter-period

--------------------------------------------------------------------------------
-- §A 补: NewtonIdentity 的抽象部分在 ℤ 实例上的转写
--------------------------------------------------------------------------------
  -- 抽象部分（参数化模块 Newton 里）的类型不能逐字重述: 里面的运算符是环包的字段。这里在 ℤ 实例上转写,
  -- 运算符写成环包的投影, 右值是 Newton.newton-step / Newton.traceRec-sound 在 ℤ 上的实例。
  -- 转写不等于重述——它与源文件的一致性由人核对（gen_method_chain.py 的说明）。
  module NewtonAtZ where
  open import Algebra.Bundles using (CommutativeRing)
  open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
  open import Data.Integer using (ℤ)
  open import Data.Integer.Properties using () renaming (+-*-commutativeRing to ℤ-comring)
  import Sovereign.Algebra.RingTheory.NewtonIdentity
  module C = CommutativeRing ℤ-comring
  module NZ = Sovereign.Algebra.RingTheory.NewtonIdentity.Newton ℤ-comring
  newton-step-ℤ : ∀ (α β : C.Carrier) (n : ℕ) →
    NZ.traceSum α β (n +ℕ 2) C.≈ C._+_ (C._*_ (C._+_ α β) (NZ.traceSum α β (suc n)))
                                (C.-_ (C._*_ (C._*_ α β) (NZ.traceSum α β n)))
  newton-step-ℤ = NZ.newton-step
  traceRec-sound-ℤ : ∀ (α β : C.Carrier) (n : ℕ) → NZ.traceRec α β n C.≈ NZ.traceSum α β (suc n)
  traceRec-sound-ℤ = NZ.traceRec-sound

--------------------------------------------------------------------------------
-- §B 闭读数（数由生成器的 Python 镜像算出; 镜像照库内定义抄并全枚举核对）
--------------------------------------------------------------------------------
module Readings where
  open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_)
  open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ)
  import Data.Integer as ℤm
  open import Data.Product using (_,_; _×_; ∃; ∃₂; proj₁; proj₂)
  open import Data.Empty using (⊥)
  open import Relation.Nullary using (¬_)
  open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym)
  open import Sovereign.Base.Trit using (T₀; T₁; T₂)
  import Sovereign.Foundation.Eisenstein as E
  import Sovereign.Algebra.FieldTower.GF27 as G27
  import Sovereign.Algebra.FieldTower.GF9 as G9
  import Sovereign.Algebra.FieldTower.FrobeniusIter as F
  import Sovereign.Algebra.RingTheory.NewtonIdentity as N2
  import Sovereign.Algebra.RingTheory.DiscriminantMatch as D
  import Sovereign.Application.Problems.BSD.BSD_L3 as B
  import Sovereign.Application.Problems.RH.Witness as W
  import Sovereign.Application.Problems.RH.WeilRigidity as WR
  import Sovereign.Application.Problems.RH.NoNormT0Even as N
  open N.NoNormPrelude using (pow3; dub)
  import Sovereign.Application.Problems.RH.WitnessViaFrobenius as M4
  import Sovereign.Application.Problems.RH.BoundaryFrobenius as M5
  import Sovereign.Foundation.Gaussian as GI
  import Sovereign.Application.Problems.RH.BoundarySquare as S
  import Sovereign.Application.Problems.RH.EigenPowerNorm as EP
  open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
  import Sovereign.Algebra.GF9FrobeniusC4 as C4
  import Sovereign.Logic.State27 as S27
  import Sovereign.Logic.Transition27 as T27
  import Sovereign.Algebra.FieldTower.FrobIterC4 as C4B
  import Sovereign.Logic.FrobIterBridge27 as FB
  one two three four six seven : ℕ
  one = suc zero
  two = suc one
  three = suc two
  four = suc three
  six = suc (suc four)
  seven = suc (suc (suc four))

  chk-iter2-alpha : F.frobIter two G27.alpha ≡ (T₁ , T₁ , T₀)
  chk-iter2-alpha = refl

  chk-char2-alpha : F.frobIter two G27.alpha ≡ F.pow27 G27.alpha (three ^ two)
  chk-char2-alpha = F.frobIter-char two G27.alpha

  chk-iter4-alpha : F.frobIter four G27.alpha ≡ (T₂ , T₁ , T₀)
  chk-iter4-alpha = refl

  chk-period-4 : F.frobIter (four + 3) G27.alpha ≡ F.frobIter four G27.alpha
  chk-period-4 = F.frobIter-period-add four G27.alpha

  chk-period-0 : F.frobIter (zero + 3) G27.alpha ≡ F.frobIter zero G27.alpha
  chk-period-0 = F.frobIter-period-add zero G27.alpha

  chk-period-4-closed : F.frobIter seven G27.alpha ≡ (T₂ , T₁ , T₀)
  chk-period-4-closed = F.frobIter-period-add four G27.alpha

  chk-cube-alpha : G27.frobenius G27.alpha ≡ (T₂ , T₁ , T₀)
  chk-cube-alpha = refl

  chk-period9-0 : F.frobIter9 (zero + 2) G9.alpha ≡ F.frobIter9 zero G9.alpha
  chk-period9-0 = F.frobIter9-period-add zero G9.alpha

  chk-iter9-1 : F.frobIter9 (suc zero) (T₁ , T₂) ≡ (T₁ , T₁)
  chk-iter9-1 = refl

  chk-order-2 : F.frobIter two G27.alpha ≡ G27.alpha → ⊥
  chk-order-2 = F.frobIter-order-2

  chk-order9-1 : F.frobIter9 (suc zero) G9.alpha ≡ G9.alpha → ⊥
  chk-order9-1 = F.frobIter9-order-1

  chk-ts-3-5-0 : N2.traceSumℤ (+ 3) (+ 5) zero ≡ + 2
  chk-ts-3-5-0 = refl

  chk-ts-3-5-1 : N2.traceSumℤ (+ 3) (+ 5) (suc zero) ≡ + 8
  chk-ts-3-5-1 = refl

  chk-ts-3-5-2 : N2.traceSumℤ (+ 3) (+ 5) (suc (suc zero)) ≡ + 34
  chk-ts-3-5-2 = refl

  chk-ts-3-5-3 : N2.traceSumℤ (+ 3) (+ 5) (suc (suc (suc zero))) ≡ + 152
  chk-ts-3-5-3 = refl

  chk-ts-3-5-4 : N2.traceSumℤ (+ 3) (+ 5) (suc (suc (suc (suc zero)))) ≡ + 706
  chk-ts-3-5-4 = refl

  chk-newton-3-5 : N2.traceSumℤ (+ 3) (+ 5) 4 ≡ ((+ 3) ℤm.+ (+ 5)) ℤm.* N2.traceSumℤ (+ 3) (+ 5) (suc two) ℤm.- ((+ 3) ℤm.* (+ 5)) ℤm.* N2.traceSumℤ (+ 3) (+ 5) two
  chk-newton-3-5 = N2.newton-rec (+ 3) (+ 5) two

  chk-tracerec-3-5 : N2.traceRecℤ (+ 3) (+ 5) three ≡ N2.traceSumℤ (+ 3) (+ 5) four
  chk-tracerec-3-5 = N2.traceRecℤ-sound (+ 3) (+ 5) three

  chk-tracerec-3-5-closed : N2.traceRecℤ (+ 3) (+ 5) three ≡ + 706
  chk-tracerec-3-5-closed = refl

  chk-par-3-1 : proj₁ (D.t-s-same-parity three one three refl) ≡ two
  chk-par-3-1 = refl

  chk-par-5-1 : proj₁ (D.t-s-same-parity (suc four) one (suc six) refl) ≡ three
  chk-par-5-1 = refl

  chk-four-norm-2-1 : (ℤm.+ 4) ℤm.* E.normᵉ (E.eis (ℤm.+ 2) (ℤm.+ 1)) ≡ + 12
  chk-four-norm-2-1 = refl

  chk-dtoz-3-1 : (E.normᵉ (E.eis (ℤm.+ 2) (ℤm.+ 1)) ≡ ℤm.+ 3) × (D.traceᵉ (E.eis (ℤm.+ 2) (ℤm.+ 1)) ≡ ℤm.+ 3) × (D.imᵉ (E.eis (ℤm.+ 2) (ℤm.+ 1)) ≡ ℤm.+ 1)
  chk-dtoz-3-1 = D.disc-to-Zomega (ℤm.+ 3) (ℤm.+ 1) (ℤm.+ 3) (ℤm.+ 2) refl refl

  chk-disc-q9-read : D.discrm (ℤm.+ 0) (ℤm.+ 9) ≡ -[1+ 35 ]
  chk-disc-q9-read = refl

  chk-disc-81-read : D.discrm (ℤm.+ 0) (ℤm.+ 81) ≡ -[1+ 323 ]
  chk-disc-81-read = refl

  chk-trec-1 : B.t-rec (+ 3) 0ℤ one ≡ -[1+ 5 ]
  chk-trec-1 = refl

  chk-trec-3 : B.t-rec (+ 3) 0ℤ three ≡ + 18
  chk-trec-3 = refl

  chk-trec-frob-1 : B.t-rec (+ 3) 0ℤ one ≡ D.traceᵉ (M4.powᵉ two M4.frobα)
  chk-trec-frob-1 = M4.t-rec-frobα one

  chk-trace-pow4 : D.traceᵉ (M4.powᵉ four M4.frobα) ≡ + 18
  chk-trace-pow4 = refl

  chk-wt4 : W.wt four ≡ 18
  chk-wt4 = trans (proj₁ (M4.witness-is-Frobenius-power four)) refl

  chk-ws3 : W.ws three ≡ 6
  chk-ws3 = trans (proj₂ (M4.witness-is-Frobenius-power three)) refl

  chk-wt3-trec : W.wt three ≡ 0
  chk-wt3-trec = trans (M4.witnessFromAlpha-matches-t-rec two) refl

  chk-pair-2 : W.wt two ≡ ℤm.∣ D.traceᵉ (M4.powᵉ two M4.frobα) ∣ × W.ws two ≡ ℤm.∣ D.imᵉ (M4.powᵉ two M4.frobα) ∣
  chk-pair-2 = M4.witness-is-Frobenius-power two

  chk-sat3-closed : 0 * 0 + 3 * (6 * 6) ≡ 4 * 27
  chk-sat3-closed = M4.witness-sat-via-Frobenius three

  chk-E2-closed : ℤm.+ 12 ≡ ℤm.+ 4 ℤm.* WR.q3
  chk-E2-closed = M4.weil-norm-E2-from-alpha

  chk-norm-pow5 : E.normᵉ (M4.powᵉ (suc four) M4.frobα) ≡ + 243
  chk-norm-pow5 = M4.norm-alphaPow (suc four)

  chk-trace-E1 : D.traceᵉ WR.alpha-E1 ≡ 0ℤ
  chk-trace-E1 = M4.wvf-trace-E1

  chk-mul-1 : M5.toN ((+ 2) ℤm.* (+ 2)) ≡ N.+ 4
  chk-mul-1 = trans (M5.toN-mul (+ 2) (+ 2)) refl

  chk-mul-2 : M5.toN ((+ 2) ℤm.* (-[1+ 0 ])) ≡ N.-[1+ 1 ]
  chk-mul-2 = trans (M5.toN-mul (+ 2) (-[1+ 0 ])) refl

  chk-mul-3 : M5.toN ((+ 2) ℤm.* (+ 0)) ≡ N.+ 0
  chk-mul-3 = trans (M5.toN-mul (+ 2) (+ 0)) refl

  chk-mul-4 : M5.toN ((-[1+ 0 ]) ℤm.* (+ 2)) ≡ N.-[1+ 1 ]
  chk-mul-4 = trans (M5.toN-mul (-[1+ 0 ]) (+ 2)) refl

  chk-mul-5 : M5.toN ((-[1+ 0 ]) ℤm.* (-[1+ 0 ])) ≡ N.+ 1
  chk-mul-5 = trans (M5.toN-mul (-[1+ 0 ]) (-[1+ 0 ])) refl

  chk-mul-6 : M5.toN ((-[1+ 0 ]) ℤm.* (+ 0)) ≡ N.+ 0
  chk-mul-6 = trans (M5.toN-mul (-[1+ 0 ]) (+ 0)) refl

  chk-mul-7 : M5.toN ((+ 0) ℤm.* (+ 2)) ≡ N.+ 0
  chk-mul-7 = trans (M5.toN-mul (+ 0) (+ 2)) refl

  chk-mul-8 : M5.toN ((+ 0) ℤm.* (-[1+ 0 ])) ≡ N.+ 0
  chk-mul-8 = trans (M5.toN-mul (+ 0) (-[1+ 0 ])) refl

  chk-mul-9 : M5.toN ((+ 0) ℤm.* (+ 0)) ≡ N.+ 0
  chk-mul-9 = trans (M5.toN-mul (+ 0) (+ 0)) refl

  chk-disc-81 : D.discrm 0ℤ (ℤm.+ 81) ≢ ℤm.- ((ℤm.+ 3) ℤm.* ((ℤm.+ 7) ℤm.* (ℤm.+ 7)))
  chk-disc-81 = M5.disc-not-match-t0 one (ℤm.+ 7)

  chk-disc-729 : D.discrm 0ℤ (ℤm.+ 729) ≢ ℤm.- ((ℤm.+ 3) ℤm.* ((-[1+ 10 ]) ℤm.* (-[1+ 10 ])))
  chk-disc-729 = M5.disc-not-match-t0 two (-[1+ 10 ])

  chk-q9-a : ∀ s → D.discrm 0ℤ (ℤm.+ 9) ≢ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))
  chk-q9-a = D.disc-not-match-q9

  chk-q9-b : ∀ s → D.discrm 0ℤ (ℤm.+ 9) ≢ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))
  chk-q9-b = M5.disc-not-match-q9-via-NoNorm

  chk-zw-0 : ¬ ∃ (λ π → (E.normᵉ π ≡ ℤm.+ 9) × (D.traceᵉ π ≡ 0ℤ))
  chk-zw-0 = M5.no-trace-zero-Zomega zero

  chk-zw-n0 : ¬ ∃ (λ π → (E.normᵉ π ≡ ℤm.+ 1) × (D.traceᵉ π ≡ 0ℤ))
  chk-zw-n0 = M5.no-trace-zero-n0

  chk-sharp : (ℤm.+ 3) ℤm.* ((ℤm.+ 2) ℤm.* (ℤm.+ 2)) ≡ (ℤm.+ 4) ℤm.* (ℤm.+ 3)
  chk-sharp = refl

  chk-sharp-zw : (E.normᵉ (E.eis (ℤm.+ 1) (ℤm.+ 2)) ≡ ℤm.+ 3) × (D.traceᵉ (E.eis (ℤm.+ 1) (ℤm.+ 2)) ≡ 0ℤ)
  chk-sharp-zw = refl , refl

  chk-bridge-negneg : M5.toN ((-[1+ 2 ]) ℤm.* (-[1+ 1 ])) ≡ N.+ 6
  chk-bridge-negneg = trans (M5.toN-mul (-[1+ 2 ]) (-[1+ 1 ])) refl

  chk-sq-pow3 : pow3 (dub three) ≡ 729
  chk-sq-pow3 = trans (S.bsq-pow3-sq three) refl

  chk-sq-zw-1 : ¬ ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- (ℤm.+ 9)) E.0ℤ)
  chk-sq-zw-1 = S.no-square-in-Zomega (suc zero)

  chk-sq-zw-2 : ¬ ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- (ℤm.+ 81)) E.0ℤ)
  chk-sq-zw-2 = S.no-square-in-Zomega (suc (suc zero))

  chk-sq-zw-3 : ¬ ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- (ℤm.+ 729)) E.0ℤ)
  chk-sq-zw-3 = S.no-square-in-Zomega (suc (suc (suc zero)))

  chk-sq-zw-4 : ¬ ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- (ℤm.+ 6561)) E.0ℤ)
  chk-sq-zw-4 = S.no-square-in-Zomega (suc (suc (suc (suc zero))))

  chk-sq-odd-0 : ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- ((ℤm.+ 3) ℤm.* ℤm.+ 1)) E.0ℤ)
  chk-sq-odd-0 = S.square-in-Zomega-odd zero

  chk-sq-odd-1 : ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- ((ℤm.+ 3) ℤm.* ℤm.+ 9)) E.0ℤ)
  chk-sq-odd-1 = S.square-in-Zomega-odd (suc zero)

  chk-sq-odd-2 : ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- ((ℤm.+ 3) ℤm.* ℤm.+ 81)) E.0ℤ)
  chk-sq-odd-2 = S.square-in-Zomega-odd (suc (suc zero))

  chk-sq-odd-3 : ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- ((ℤm.+ 3) ℤm.* ℤm.+ 729)) E.0ℤ)
  chk-sq-odd-3 = S.square-in-Zomega-odd (suc (suc (suc zero)))

  chk-sq-odd-witness : M4.powᵉ three M4.frobα ≡ E.eis -[1+ 2 ] -[1+ 5 ]
  chk-sq-odd-witness = refl

  chk-sq-odd-square : M4.powᵉ three M4.frobα E.*ᵉ M4.powᵉ three M4.frobα ≡ E.eis -[1+ 26 ] E.0ℤ
  chk-sq-odd-square = refl

  chk-sq-gauss-1 : ∃ (λ ζ → ζ GI.*ᵢ ζ ≡ GI.gi (ℤm.- (ℤm.+ 9)) GI.z0)
  chk-sq-gauss-1 = S.square-in-Gaussian one

  chk-sq-gauss-closed : GI.gi GI.z0 (ℤm.+ 3) GI.*ᵢ GI.gi GI.z0 (ℤm.+ 3) ≡ GI.gi -[1+ 8 ] GI.z0
  chk-sq-gauss-closed = refl

  chk-sq-tzs : E.eis (+ 2) (+ 4) E.*ᵉ E.eis (+ 2) (+ 4) ≡ E.eis -[1+ 11 ] E.0ℤ
  chk-sq-tzs = S.trace-zero-square (E.eis (+ 2) (+ 4)) refl

  chk-sq-char : E.eis (+ 2) (+ 1) E.*ᵉ E.eis (+ 2) (+ 1) E.+ᵉ E.eis (+ 3) E.0ℤ ≡ E.eis (+ 6) (+ 3)
  chk-sq-char = trans (S.char-poly (E.eis (+ 2) (+ 1))) refl

  chk-ep-pow9-2 : N2.powℤ two (ℤm.+ 9) ≡ ℤm.+ 81
  chk-ep-pow9-2 = EP.ep-pow9 two

  chk-ep-trec-E2-0 : B.t-rec (ℤm.+ 3) WR.t1-E2 zero ≡ WR.t1-E2
  chk-ep-trec-E2-0 = EP.ep-t-rec-E2 zero

  chk-ep-trec-E2-1 : B.t-rec (ℤm.+ 3) WR.t1-E2 one ≡ WR.t2-E2
  chk-ep-trec-E2-1 = trans (EP.ep-t-rec-E2 one) refl

  chk-ep-trec-E6-1 : B.t-rec (ℤm.+ 3) WR.t1-E6 one ≡ WR.t2-E6
  chk-ep-trec-E6-1 = trans (EP.ep-t-rec-E6 one) refl

  chk-ep-trec-E2-3 : B.t-rec (ℤm.+ 3) WR.t1-E2 three ≡ -[1+ 8 ]
  chk-ep-trec-E2-3 = trans (EP.ep-t-rec-E2 three) refl

  chk-ep-trec-E6-3 : B.t-rec (ℤm.+ 3) WR.t1-E6 three ≡ -[1+ 8 ]
  chk-ep-trec-E6-3 = trans (EP.ep-t-rec-E6 three) refl

  chk-ep-trec-E2-9-1 : B.t-rec (ℤm.+ 9) WR.t2-E2 one ≡ -[1+ 8 ]
  chk-ep-trec-E2-9-1 = trans (EP.ep-t-rec-E2-9 one) refl

  chk-ep-norm-E2-3 : E.normᵉ (M4.powᵉ three WR.alpha-E2) ≡ ℤm.+ 27
  chk-ep-norm-E2-3 = trans (EP.ep-norm-pow-E2 three) refl

  chk-ep-norm-E6-4 : E.normᵉ (M4.powᵉ four WR.alpha-E6) ≡ ℤm.+ 81
  chk-ep-norm-E6-4 = EP.ep-norm-pow-E6 four

  chk-ep-norm-E2-9-2 : E.normᵉ (M4.powᵉ two WR.alpha-E2-9) ≡ ℤm.+ 81
  chk-ep-norm-E2-9-2 = EP.ep-norm-pow-E2-9 two

  chk-ep-weil-E2-2 : (ℤm.+ 3) ℤm.* (ℤm.+ 3) ℤm.+ (ℤm.+ 3) ℤm.* (-[1+ 2 ] ℤm.* -[1+ 2 ]) ≡ (ℤm.+ 4) ℤm.* ℤm.+ 9
  chk-ep-weil-E2-2 = EP.ep-weil-norm-E2 two (ℤm.+ 3) -[1+ 2 ] refl refl

  chk-ep-weil-E2-9-1 : (ℤm.+ 3) ℤm.* (ℤm.+ 3) ℤm.+ (ℤm.+ 3) ℤm.* ((ℤm.+ 3) ℤm.* (ℤm.+ 3)) ≡ (ℤm.+ 4) ℤm.* ℤm.+ 9
  chk-ep-weil-E2-9-1 = EP.ep-weil-norm-E2-9 one (ℤm.+ 3) (ℤm.+ 3) refl refl

  chk-ep-witness-E2 : ∃₂ λ t s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ 3
  chk-ep-witness-E2 = EP.ep-witness-from-norm (M4.powᵉ one WR.alpha-E2) (ℤm.+ 3) (EP.ep-norm-pow-E2 one)

  chk-ep-witness-E2-9 : ∃₂ λ t s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ 9
  chk-ep-witness-E2-9 = EP.ep-witness-from-norm (M4.powᵉ one WR.alpha-E2-9) (ℤm.+ 9) (EP.ep-norm-pow-E2-9 one)

  chk-ep-E6-cube : WR.alpha-E6 E.*ᵉ WR.alpha-E6 E.*ᵉ WR.alpha-E6 ≡ E.eis (ℤm.+ 3) (ℤm.+ 6)
  chk-ep-E6-cube = EP.ep-alpha-E6-cube

  chk-ep-E2-sq-unit : WR.alpha-E2 E.*ᵉ WR.alpha-E2 E.*ᵉ E.eis 0ℤ (ℤm.+ 1) ≡ E.eis (ℤm.+ 3) (ℤm.+ 3)
  chk-ep-E2-sq-unit = EP.ep-alpha-E2-sq-unit

  chk-c4-pow-2 : C4.alphaPow (fsuc (fsuc fzero)) ≡ G9.gf9-pow G9.alpha two
  chk-c4-pow-2 = C4B.c4-alphaPow-pow (fsuc (fsuc fzero))

  chk-c4-even-2 : F.frobIter9 two (C4.alphaPow (fsuc fzero)) ≡ C4.alphaPow (fsuc fzero)
  chk-c4-even-2 = C4B.c4-even one (fsuc fzero)

  chk-c4-odd-3 : F.frobIter9 three (C4.alphaPow (fsuc fzero)) ≡ C4.alphaPow (fsuc (fsuc (fsuc fzero)))
  chk-c4-odd-3 = C4B.c4-odd one (fsuc fzero)

  chk-c4-odd-3-closed : F.frobIter9 three (C4.alphaPow (fsuc fzero)) ≡ (T₀ , T₂)
  chk-c4-odd-3-closed = trans (C4B.c4-odd one (fsuc fzero)) refl

  chk-c4-sigma : F.frobIter9 one (C4.alphaPow (fsuc fzero)) ≡ C4.alphaPow (fsuc (fsuc (fsuc fzero)))
  chk-c4-sigma = C4B.c4-sigma (fsuc fzero)

  chk-c4-odd-inverse : C4.alphaPow (fsuc fzero) G9.*gf9 F.frobIter9 three (C4.alphaPow (fsuc fzero)) ≡ G9.gf9-one
  chk-c4-odd-inverse = C4B.c4-odd-inverse one (fsuc fzero)

  chk-c4-even-square : C4.alphaPow (fsuc fzero) G9.*gf9 F.frobIter9 two (C4.alphaPow (fsuc fzero)) ≡ C4.alphaPow (fsuc fzero) G9.*gf9 C4.alphaPow (fsuc fzero)
  chk-c4-even-square = C4B.c4-even-square one (fsuc fzero)

  chk-s27-bridge-2 : S27.st27-toGF (FB.frob27-iter two (S27.gfTo-st27 G27.alpha)) ≡ F.frobIter two G27.alpha
  chk-s27-bridge-2 = FB.frob27-iter-toGF two (S27.gfTo-st27 G27.alpha)

  chk-s27-bridge-2-closed : S27.st27-toGF (FB.frob27-iter two (S27.gfTo-st27 G27.alpha)) ≡ (T₁ , T₁ , T₀)
  chk-s27-bridge-2-closed = trans (FB.frob27-iter-toGF two (S27.gfTo-st27 G27.alpha)) refl

  chk-s27-period-0 : FB.frob27-iter three (S27.gfTo-st27 G27.alpha) ≡ (S27.gfTo-st27 G27.alpha)
  chk-s27-period-0 = FB.frob27-iter-period zero (S27.gfTo-st27 G27.alpha)

  chk-s27-period-4 : FB.frob27-iter (four + 3) (S27.gfTo-st27 G27.alpha) ≡ FB.frob27-iter four (S27.gfTo-st27 G27.alpha)
  chk-s27-period-4 = FB.frob27-iter-period four (S27.gfTo-st27 G27.alpha)

  chk-s27-add : FB.frob27-iter (two + three) (S27.gfTo-st27 G27.alpha) ≡ FB.frob27-iter two (FB.frob27-iter three (S27.gfTo-st27 G27.alpha))
  chk-s27-add = FB.frob27-iter-add two three (S27.gfTo-st27 G27.alpha)

  chk-s27-iter-1 : FB.frob27-iter one (S27.gfTo-st27 G27.alpha) ≡ T27.frob27 (S27.gfTo-st27 G27.alpha)
  chk-s27-iter-1 = refl

--------------------------------------------------------------------------------
-- §C 闭包见证
--------------------------------------------------------------------------------
module Closure where
  open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_)
  open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ)
  import Data.Integer as ℤm
  open import Data.Product using (_,_; _×_; ∃; ∃₂; proj₁; proj₂)
  open import Data.Empty using (⊥)
  open import Relation.Nullary using (¬_)
  open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym)
  open import Sovereign.Base.Trit using (T₀; T₁; T₂)
  import Sovereign.Foundation.Eisenstein as E
  import Sovereign.Algebra.FieldTower.GF27 as G27
  import Sovereign.Algebra.FieldTower.GF9 as G9
  import Sovereign.Algebra.FieldTower.FrobeniusIter as F
  import Sovereign.Algebra.RingTheory.NewtonIdentity as N2
  import Sovereign.Algebra.RingTheory.DiscriminantMatch as D
  import Sovereign.Application.Problems.BSD.BSD_L3 as B
  import Sovereign.Application.Problems.RH.Witness as W
  import Sovereign.Application.Problems.RH.WeilRigidity as WR
  import Sovereign.Application.Problems.RH.NoNormT0Even as N
  open N.NoNormPrelude using (pow3; dub)
  import Sovereign.Application.Problems.RH.WitnessViaFrobenius as M4
  import Sovereign.Application.Problems.RH.BoundaryFrobenius as M5
  import Sovereign.Foundation.Gaussian as GI
  import Sovereign.Application.Problems.RH.BoundarySquare as S
  import Sovereign.Application.Problems.RH.EigenPowerNorm as EP
  open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
  import Sovereign.Algebra.GF9FrobeniusC4 as C4
  import Sovereign.Logic.State27 as S27
  import Sovereign.Logic.Transition27 as T27
  import Sovereign.Algebra.FieldTower.FrobIterC4 as C4B
  import Sovereign.Logic.FrobIterBridge27 as FB
  one two three four six seven : ℕ
  one = suc zero
  two = suc one
  three = suc two
  four = suc three
  six = suc (suc four)
  seven = suc (suc (suc four))

  -- 闭包见证（类型层）: 核心桥 M4 的定理类型里, 被桥接的对象逐个出现。定量的闭包实测见 measure_closure.py。
  clos-t-rec : (∀ n → B.t-rec (ℤm.+ 3) 0ℤ n ≡ D.traceᵉ (M4.powᵉ (suc n) M4.frobα))
  clos-t-rec = M4.t-rec-frobα
  clos-newton : (∀ α β n → B.t-rec (α ℤm.* β) (α ℤm.+ β) n ≡ N2.powℤ (suc n) α ℤm.+ N2.powℤ (suc n) β)
  clos-newton = M4.t-rec-as-trace
  clos-witness : (∀ n → W.wt n ≡ ℤm.∣ D.traceᵉ (M4.powᵉ n M4.frobα) ∣ × W.ws n ≡ ℤm.∣ D.imᵉ (M4.powᵉ n M4.frobα) ∣)
  clos-witness = M4.witness-is-Frobenius-power
  clos-sat : (∀ n → W.Sat n)
  clos-sat = M4.witness-sat-via-Frobenius
  clos-alpha : (E.normᵉ WR.alpha-E1 ≡ ℤm.+ 3)
  clos-alpha = M4.norm-frobα
  clos-no-norm : (∀ m s → (ℤm.+ 3) ℤm.* (s ℤm.* s) ≢ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 (suc (suc (dub m)))))
  clos-no-norm = M5.no-t0even-ℤ
  clos-boundary : (∀ m → ¬ ∃ (λ π → (E.normᵉ π ≡ ℤm.+ (pow3 (suc (suc (dub m))))) × (D.traceᵉ π ≡ 0ℤ)))
  clos-boundary = M5.no-trace-zero-Zomega
  clos-square : (∀ k → ¬ ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- (ℤm.+ (pow3 (dub k)))) E.0ℤ))
  clos-square = S.no-square-in-Zomega
  clos-square-gauss : (∀ k → ∃ (λ ζ → ζ GI.*ᵢ ζ ≡ GI.gi (ℤm.- (ℤm.+ (pow3 (dub k)))) GI.z0))
  clos-square-gauss = S.square-in-Gaussian
  clos-eigen : (∀ n t s → D.traceᵉ (M4.powᵉ n WR.alpha-E2-9) ≡ t → D.imᵉ (M4.powᵉ n WR.alpha-E2-9) ≡ s →
                t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 (dub n)))
  clos-eigen = EP.ep-weil-norm-E2-9
  -- 两座桥（接 M1）: 类型里同时出现 M1 的迭代与被桥接的对象
  clos-c4 : (∀ m k → F.frobIter9 (suc (m + m)) (C4.alphaPow k) ≡ C4.alphaPow (C4.inv4 k))
  clos-c4 = C4B.c4-odd
  clos-state : (∀ n s → S27.st27-toGF (FB.frob27-iter n s) ≡ F.frobIter n (S27.st27-toGF s))
  clos-state = FB.frob27-iter-toGF
