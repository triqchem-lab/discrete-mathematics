{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTryte729Split —— Logic.Tryte729Split / Logic.Tryte729Table 的独立检查件
--
-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-tryte729/gen_tryte729.py 生成（--write-check）。
-- §1 把两个模块的每一条顶层签名重述一遍（chk-名字：类型逐字取自模块源文件）——名字存在，且类型与模块里的一致；
-- §2 是内核直接归约的实例，数值由同一脚本的 Python 镜像算出（不是手打）：
--     242 → 243（低 2 trit 满 8，加 1 向首进位）、100 → 101（不进位）、728 → 0（全 2，回绕）、720 → 721。
-- 全称的结论（往返、拆分 = 按数字读、进位链 = 算术增量）在两个模块里已经证完，这里不重证，只做引用与实例。
-- 负控制在 probe-tryte729/neg/（neg_control.sh）。本文件只做检查，不新增 postulate / hole / REWRITE 规则。
module CheckTryte729Split where

open import Data.Bool using (Bool; false; true)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _%_)
open import Data.Fin using (Fin; combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToℕ; tritToFin3)
open import Sovereign.Logic.State27 using (State27; st27-code)
open import Sovereign.Synthesis.Homotopy.T6CayleyVec using (T6Vec)
open import Sovereign.Logic.BridgeT6State27 using (t6Vec6-to-pair27)
open import Sovereign.Logic.Tryte729Split
open import Sovereign.Logic.Tryte729Table

-- ===== §1a Logic.Tryte729Split：64 条顶层签名 =====

chk-State9 : Set
chk-State9 = State9

chk-State81 : Set
chk-State81 = State81

chk-lin9 : State9 → ℕ
chk-lin9 = lin9

chk-lin81 : State81 → ℕ
chk-lin81 = lin81

chk-st9-code : State9 → Fin 9
chk-st9-code = st9-code

chk-st9-decode : Fin 9 → State9
chk-st9-decode = st9-decode

chk-st81-code : State81 → Fin 81
chk-st81-code = st81-code

chk-st81-decode : Fin 81 → State81
chk-st81-decode = st81-decode

chk-toℕ-st9-code : ∀ s → toℕ (st9-code s) ≡ lin9 s
chk-toℕ-st9-code = toℕ-st9-code

chk-toℕ-st81-code : ∀ s → toℕ (st81-code s) ≡ lin81 s
chk-toℕ-st81-code = toℕ-st81-code

chk-st9-decode-code : ∀ s → st9-decode (st9-code s) ≡ s
chk-st9-decode-code = st9-decode-code

chk-st81-decode-code : ∀ s → st81-decode (st81-code s) ≡ s
chk-st81-decode-code = st81-decode-code

chk-st9-code-decode : ∀ k → st9-code (st9-decode k) ≡ k
chk-st9-code-decode = st9-code-decode

chk-st81-code-decode : ∀ k → st81-code (st81-decode k) ≡ k
chk-st81-code-decode = st81-code-decode

chk-vec→fin : ∀ n → Vec Trit n → Fin (3 ^ n)
chk-vec→fin = vec→fin

chk-fin→vec : ∀ n → Fin (3 ^ n) → Vec Trit n
chk-fin→vec = fin→vec

chk-fin→vec-vec→fin : ∀ n (v : Vec Trit n) → fin→vec n (vec→fin n v) ≡ v
chk-fin→vec-vec→fin = fin→vec-vec→fin

chk-vec→fin-fin→vec : ∀ n (k : Fin (3 ^ n)) → vec→fin n (fin→vec n k) ≡ k
chk-vec→fin-fin→vec = vec→fin-fin→vec

chk-lin : ∀ n → Vec Trit n → ℕ
chk-lin = lin

chk-toℕ-tritToFin3 : ∀ x → toℕ (tritToFin3 x) ≡ tritToℕ x
chk-toℕ-tritToFin3 = toℕ-tritToFin3

chk-toℕ-vec→fin : ∀ n (v : Vec Trit n) → toℕ (vec→fin n v) ≡ lin n v
chk-toℕ-vec→fin = toℕ-vec→fin

chk-Tryte₆ : Set
chk-Tryte₆ = Tryte₆

chk-trite→fin : Tryte₆ → Fin 729
chk-trite→fin = trite→fin

chk-fin→trite : Fin 729 → Tryte₆
chk-fin→trite = fin→trite

chk-lin6 : Tryte₆ → ℕ
chk-lin6 = lin6

chk-fin→trite-trite→fin : ∀ (t : Tryte₆) → fin→trite (trite→fin t) ≡ t
chk-fin→trite-trite→fin = fin→trite-trite→fin

chk-trite→fin-fin→trite : ∀ (k : Fin 729) → trite→fin (fin→trite k) ≡ k
chk-trite→fin-fin→trite = trite→fin-fin→trite

chk-toℕ-trite→fin : ∀ (t : Tryte₆) → toℕ (trite→fin t) ≡ lin6 t
chk-toℕ-trite→fin = toℕ-trite→fin

chk-High4 : Set
chk-High4 = High4

chk-Low2 : Set
chk-Low2 = Low2

chk-front4 : Tryte₆ → High4
chk-front4 = front4

chk-back2 : Tryte₆ → Low2
chk-back2 = back2

chk-join6 : High4 → Low2 → Tryte₆
chk-join6 = join6

chk-front4-join6 : ∀ hi lo → front4 (join6 hi lo) ≡ hi
chk-front4-join6 = front4-join6

chk-back2-join6 : ∀ hi lo → back2 (join6 hi lo) ≡ lo
chk-back2-join6 = back2-join6

chk-join6-front4-back2 : ∀ (t : Tryte₆) → join6 (front4 t) (back2 t) ≡ t
chk-join6-front4-back2 = join6-front4-back2

chk-head27 : Tryte₆ → State27
chk-head27 = head27

chk-tail27 : Tryte₆ → State27
chk-tail27 = tail27

chk-vec→T6 : ∀ n → Vec Trit n → T6Vec n
chk-vec→T6 = vec→T6

chk-T6→vec : ∀ n → T6Vec n → Vec Trit n
chk-T6→vec = T6→vec

chk-T6→vec-vec→T6 : ∀ n (v : Vec Trit n) → T6→vec n (vec→T6 n v) ≡ v
chk-T6→vec-vec→T6 = T6→vec-vec→T6

chk-vec→T6-T6→vec : ∀ n (v : T6Vec n) → vec→T6 n (T6→vec n v) ≡ v
chk-vec→T6-T6→vec = vec→T6-T6→vec

chk-trite→T6-pair : ∀ (t : Tryte₆) → t6Vec6-to-pair27 (vec→T6 6 t) ≡ (head27 t , tail27 t)
chk-trite→T6-pair = trite→T6-pair

chk-split729 : Fin 729 → State81 × State9
chk-split729 = split729

chk-join729 : State81 × State9 → Fin 729
chk-join729 = join729

chk-split-join729 : ∀ s → split729 (join729 s) ≡ s
chk-split-join729 = split-join729

chk-join-split729 : ∀ k → join729 (split729 k) ≡ k
chk-join-split729 = join-split729

chk-st9→low2 : State9 → Low2
chk-st9→low2 = st9→low2

chk-low2→st9 : Low2 → State9
chk-low2→st9 = low2→st9

chk-st81→high4 : State81 → High4
chk-st81→high4 = st81→high4

chk-high4→st81 : High4 → State81
chk-high4→st81 = high4→st81

chk-low2→st9-st9→low2 : ∀ s → low2→st9 (st9→low2 s) ≡ s
chk-low2→st9-st9→low2 = low2→st9-st9→low2

chk-st9→low2-low2→st9 : ∀ v → st9→low2 (low2→st9 v) ≡ v
chk-st9→low2-low2→st9 = st9→low2-low2→st9

chk-high4→st81-st81→high4 : ∀ s → high4→st81 (st81→high4 s) ≡ s
chk-high4→st81-st81→high4 = high4→st81-st81→high4

chk-st81→high4-high4→st81 : ∀ v → st81→high4 (high4→st81 v) ≡ v
chk-st81→high4-high4→st81 = st81→high4-high4→st81

chk-carry→ℕ : Bool → ℕ
chk-carry→ℕ = carry→ℕ

chk-incT : Trit → Bool × Trit
chk-incT = incT

chk-incT-lin : ∀ x → tritToℕ (proj₂ (incT x)) + 3 * carry→ℕ (proj₁ (incT x)) ≡ suc (tritToℕ x)
chk-incT-lin = incT-lin

chk-ripple : ∀ n → Vec Trit n → Bool × Vec Trit n
chk-ripple = ripple

chk-inc9 : State9 → Bool × State9
chk-inc9 = inc9

chk-inc81 : State81 → Bool × State81
chk-inc81 = inc81

chk-inc-split : State81 × State9 → State81 × State9
chk-inc-split = inc-split

chk-inc729 : Fin 729 → Fin 729
chk-inc729 = inc729

chk-incTryte : Tryte₆ → Tryte₆
chk-incTryte = incTryte


-- ===== §1b Logic.Tryte729Table：7 条顶层签名 =====

chk-split-trite : ∀ t → split729 (trite→fin t) ≡ (high4→st81 (front4 t) , low2→st9 (back2 t))
chk-split-trite = split-trite

chk-inc9-toℕ : ∀ s → lin9 (proj₂ (inc9 s)) + 9 * carry→ℕ (proj₁ (inc9 s)) ≡ suc (lin9 s)
chk-inc9-toℕ = inc9-toℕ

chk-inc81-toℕ : ∀ s → lin81 (proj₂ (inc81 s)) + 81 * carry→ℕ (proj₁ (inc81 s)) ≡ suc (lin81 s)
chk-inc81-toℕ = inc81-toℕ

chk-inc729-toℕ : ∀ t → toℕ (inc729 (trite→fin t)) ≡ suc (toℕ (trite→fin t)) % 729
chk-inc729-toℕ = inc729-toℕ

chk-incTryte-inc729 : ∀ t → trite→fin (incTryte t) ≡ inc729 (trite→fin t)
chk-incTryte-inc729 = incTryte-inc729

chk-pair27-trite : ∀ t → combine (st27-code (head27 t)) (st27-code (tail27 t)) ≡ trite→fin t
chk-pair27-trite = pair27-trite

chk-inc729-toℕᶠ : ∀ k → toℕ (inc729 k) ≡ suc (toℕ k) % 729
chk-inc729-toℕᶠ = inc729-toℕᶠ


-- ===== §2a 四个实例：编码、拆分、增量、往返 =====
t242 : Tryte₆
t242 = T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ []

chk-toℕ-242 : toℕ (trite→fin t242) ≡ 242
chk-toℕ-242 = refl

chk-lin6-242 : lin6 t242 ≡ 242
chk-lin6-242 = refl

chk-fin→trite-242 : fin→trite (trite→fin t242) ≡ t242
chk-fin→trite-242 = refl

chk-front4-242 : front4 t242 ≡ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ []
chk-front4-242 = refl

chk-back2-242 : back2 t242 ≡ T₂ ∷ T₂ ∷ []
chk-back2-242 = refl

chk-split-242 : split729 (trite→fin t242) ≡ ((fzero , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))
chk-split-242 = refl

chk-join-split-242 : join729 (split729 (trite→fin t242)) ≡ trite→fin t242
chk-join-split-242 = refl

chk-split-join-242 : split729 (join729 ((fzero , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))) ≡ ((fzero , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))
chk-split-join-242 = refl

chk-inc-242 : split729 (inc729 (trite→fin t242)) ≡ ((fsuc fzero , (fzero , fzero , fzero)) , (fzero , fzero))
chk-inc-242 = refl

chk-inc-split-242 : inc-split ((fzero , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero))) ≡ ((fsuc fzero , (fzero , fzero , fzero)) , (fzero , fzero))
chk-inc-split-242 = refl

chk-incTryte-242 : incTryte t242 ≡ T₁ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ []
chk-incTryte-242 = refl

chk-toℕ-incTryte-242 : toℕ (trite→fin (incTryte t242)) ≡ 243
chk-toℕ-incTryte-242 = refl

chk-ripple-242 : ripple 6 t242 ≡ (false , T₁ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ [])
chk-ripple-242 = refl

chk-head27-242 : head27 t242 ≡ (fzero , fsuc (fsuc fzero) , fsuc (fsuc fzero))
chk-head27-242 = refl

chk-tail27-242 : tail27 t242 ≡ (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))
chk-tail27-242 = refl

chk-pair27-242 : combine (st27-code (head27 t242)) (st27-code (tail27 t242)) ≡ trite→fin t242
chk-pair27-242 = refl

t100 : Tryte₆
t100 = T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []

chk-toℕ-100 : toℕ (trite→fin t100) ≡ 100
chk-toℕ-100 = refl

chk-lin6-100 : lin6 t100 ≡ 100
chk-lin6-100 = refl

chk-fin→trite-100 : fin→trite (trite→fin t100) ≡ t100
chk-fin→trite-100 = refl

chk-front4-100 : front4 t100 ≡ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ []
chk-front4-100 = refl

chk-back2-100 : back2 t100 ≡ T₀ ∷ T₁ ∷ []
chk-back2-100 = refl

chk-split-100 : split729 (trite→fin t100) ≡ ((fzero , (fsuc fzero , fzero , fsuc (fsuc fzero))) , (fzero , fsuc fzero))
chk-split-100 = refl

chk-join-split-100 : join729 (split729 (trite→fin t100)) ≡ trite→fin t100
chk-join-split-100 = refl

chk-split-join-100 : split729 (join729 ((fzero , (fsuc fzero , fzero , fsuc (fsuc fzero))) , (fzero , fsuc fzero))) ≡ ((fzero , (fsuc fzero , fzero , fsuc (fsuc fzero))) , (fzero , fsuc fzero))
chk-split-join-100 = refl

chk-inc-100 : split729 (inc729 (trite→fin t100)) ≡ ((fzero , (fsuc fzero , fzero , fsuc (fsuc fzero))) , (fzero , fsuc (fsuc fzero)))
chk-inc-100 = refl

chk-inc-split-100 : inc-split ((fzero , (fsuc fzero , fzero , fsuc (fsuc fzero))) , (fzero , fsuc fzero)) ≡ ((fzero , (fsuc fzero , fzero , fsuc (fsuc fzero))) , (fzero , fsuc (fsuc fzero)))
chk-inc-split-100 = refl

chk-incTryte-100 : incTryte t100 ≡ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₂ ∷ []
chk-incTryte-100 = refl

chk-toℕ-incTryte-100 : toℕ (trite→fin (incTryte t100)) ≡ 101
chk-toℕ-incTryte-100 = refl

chk-ripple-100 : ripple 6 t100 ≡ (false , T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₂ ∷ [])
chk-ripple-100 = refl

chk-head27-100 : head27 t100 ≡ (fzero , fsuc fzero , fzero)
chk-head27-100 = refl

chk-tail27-100 : tail27 t100 ≡ (fsuc (fsuc fzero) , fzero , fsuc fzero)
chk-tail27-100 = refl

chk-pair27-100 : combine (st27-code (head27 t100)) (st27-code (tail27 t100)) ≡ trite→fin t100
chk-pair27-100 = refl

t728 : Tryte₆
t728 = T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ []

chk-toℕ-728 : toℕ (trite→fin t728) ≡ 728
chk-toℕ-728 = refl

chk-lin6-728 : lin6 t728 ≡ 728
chk-lin6-728 = refl

chk-fin→trite-728 : fin→trite (trite→fin t728) ≡ t728
chk-fin→trite-728 = refl

chk-front4-728 : front4 t728 ≡ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ []
chk-front4-728 = refl

chk-back2-728 : back2 t728 ≡ T₂ ∷ T₂ ∷ []
chk-back2-728 = refl

chk-split-728 : split729 (trite→fin t728) ≡ ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))
chk-split-728 = refl

chk-join-split-728 : join729 (split729 (trite→fin t728)) ≡ trite→fin t728
chk-join-split-728 = refl

chk-split-join-728 : split729 (join729 ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))) ≡ ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))
chk-split-join-728 = refl

chk-inc-728 : split729 (inc729 (trite→fin t728)) ≡ ((fzero , (fzero , fzero , fzero)) , (fzero , fzero))
chk-inc-728 = refl

chk-inc-split-728 : inc-split ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero))) ≡ ((fzero , (fzero , fzero , fzero)) , (fzero , fzero))
chk-inc-split-728 = refl

chk-incTryte-728 : incTryte t728 ≡ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ []
chk-incTryte-728 = refl

chk-toℕ-incTryte-728 : toℕ (trite→fin (incTryte t728)) ≡ 0
chk-toℕ-incTryte-728 = refl

chk-ripple-728 : ripple 6 t728 ≡ (true , T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ [])
chk-ripple-728 = refl

chk-head27-728 : head27 t728 ≡ (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))
chk-head27-728 = refl

chk-tail27-728 : tail27 t728 ≡ (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))
chk-tail27-728 = refl

chk-pair27-728 : combine (st27-code (head27 t728)) (st27-code (tail27 t728)) ≡ trite→fin t728
chk-pair27-728 = refl

t720 : Tryte₆
t720 = T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₀ ∷ []

chk-toℕ-720 : toℕ (trite→fin t720) ≡ 720
chk-toℕ-720 = refl

chk-lin6-720 : lin6 t720 ≡ 720
chk-lin6-720 = refl

chk-fin→trite-720 : fin→trite (trite→fin t720) ≡ t720
chk-fin→trite-720 = refl

chk-front4-720 : front4 t720 ≡ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ []
chk-front4-720 = refl

chk-back2-720 : back2 t720 ≡ T₀ ∷ T₀ ∷ []
chk-back2-720 = refl

chk-split-720 : split729 (trite→fin t720) ≡ ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fzero , fzero))
chk-split-720 = refl

chk-join-split-720 : join729 (split729 (trite→fin t720)) ≡ trite→fin t720
chk-join-split-720 = refl

chk-split-join-720 : split729 (join729 ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fzero , fzero))) ≡ ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fzero , fzero))
chk-split-join-720 = refl

chk-inc-720 : split729 (inc729 (trite→fin t720)) ≡ ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fzero , fsuc fzero))
chk-inc-720 = refl

chk-inc-split-720 : inc-split ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fzero , fzero)) ≡ ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fzero , fsuc fzero))
chk-inc-split-720 = refl

chk-incTryte-720 : incTryte t720 ≡ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []
chk-incTryte-720 = refl

chk-toℕ-incTryte-720 : toℕ (trite→fin (incTryte t720)) ≡ 721
chk-toℕ-incTryte-720 = refl

chk-ripple-720 : ripple 6 t720 ≡ (false , T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₁ ∷ [])
chk-ripple-720 = refl

chk-head27-720 : head27 t720 ≡ (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))
chk-head27-720 = refl

chk-tail27-720 : tail27 t720 ≡ (fsuc (fsuc fzero) , fzero , fzero)
chk-tail27-720 = refl

chk-pair27-720 : combine (st27-code (head27 t720)) (st27-code (tail27 t720)) ≡ trite→fin t720
chk-pair27-720 = refl

-- ===== §2b 进位链：一位、低 2 trit、高 4 trit =====
chk-incT-0 : incT T₀ ≡ (false , T₁)
chk-incT-0 = refl

chk-incT-1 : incT T₁ ≡ (false , T₂)
chk-incT-1 = refl

chk-incT-2 : incT T₂ ≡ (true , T₀)
chk-incT-2 = refl

chk-carry→ℕ-false : carry→ℕ false ≡ zero
chk-carry→ℕ-false = refl

chk-carry→ℕ-true : carry→ℕ true ≡ suc zero
chk-carry→ℕ-true = refl

chk-inc9-01 : inc9 (fzero , fsuc fzero) ≡ (false , (fzero , fsuc (fsuc fzero)))
chk-inc9-01 = refl

chk-inc9-21 : inc9 (fsuc (fsuc fzero) , fsuc fzero) ≡ (false , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))
chk-inc9-21 = refl

chk-inc9-22 : inc9 (fsuc (fsuc fzero) , fsuc (fsuc fzero)) ≡ (true , (fzero , fzero))
chk-inc9-22 = refl

chk-inc81-0001 : inc81 (fzero , (fzero , fzero , fsuc fzero)) ≡ (false , (fzero , (fzero , fzero , fsuc (fsuc fzero))))
chk-inc81-0001 = refl

chk-inc81-2212 : inc81 (fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc fzero , fsuc (fsuc fzero))) ≡ (false , (fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fzero)))
chk-inc81-2212 = refl

chk-inc81-2222 : inc81 (fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) ≡ (true , (fzero , (fzero , fzero , fzero)))
chk-inc81-2222 = refl

-- ===== §2c 任意长度：位置编码与位置读数 =====
chk-vec→fin-3 : toℕ (vec→fin 3 (T₁ ∷ T₀ ∷ T₂ ∷ [])) ≡ 11
chk-vec→fin-3 = refl

chk-fin→vec-3 : fin→vec 3 (vec→fin 3 (T₁ ∷ T₀ ∷ T₂ ∷ [])) ≡ T₁ ∷ T₀ ∷ T₂ ∷ []
chk-fin→vec-3 = refl

chk-vec→fin-5 : toℕ (vec→fin 5 (T₂ ∷ T₀ ∷ T₁ ∷ T₁ ∷ T₀ ∷ [])) ≡ 174
chk-vec→fin-5 = refl

chk-fin→vec-5 : fin→vec 5 (vec→fin 5 (T₂ ∷ T₀ ∷ T₁ ∷ T₁ ∷ T₀ ∷ [])) ≡ T₂ ∷ T₀ ∷ T₁ ∷ T₁ ∷ T₀ ∷ []
chk-fin→vec-5 = refl

