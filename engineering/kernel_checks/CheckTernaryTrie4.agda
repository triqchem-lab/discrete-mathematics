{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTernaryTrie4 —— Logic.TernaryTrie4 的独立检查件
--
-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-tryte729/gen_trie4.py 生成（--write-check）。
-- §1 把模块的每一条顶层签名重述一遍（chk-名字：类型逐字取自模块源文件）——名字存在，且类型与模块里的一致；
-- §2 是内核直接归约的实例，数值由同一脚本的 Python 镜像算出（不是手打）：
--     叶子 (1,0,2,1) = 34；前三层 (1,0,2) = 11；前缀 (1,0) 的码是 3，深度 4 下面的叶子是 27..35。
-- 全称的结论（前缀分解律、前缀段、前缀分离、与 State27 / Fin 81 的桥）在模块里已经证完，这里不重证。
-- 负控制在 probe-tryte729/neg/（neg_control.sh）。本文件只做检查，不新增 postulate / hole / REWRITE 规则。
module CheckTernaryTrie4 where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_)
open import Data.Fin using (Fin; combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToℕ; tritToFin3)
open import Sovereign.Algebra.FieldTower.GF27 using (GF27)
open import Sovereign.Logic.State27 using (State27; lin27; st27-code; st27-toGF; gfTo-st27)
open import Sovereign.Logic.Tryte729Split using (vec→fin; fin→vec; lin; State81; lin81; st81-code; high4→st81)
open import Sovereign.Logic.TernaryTrie4

-- ===== §1 Logic.TernaryTrie4：53 条顶层签名 =====

chk-trie-leaf : Trie zero
chk-trie-leaf = trie-leaf

chk-trie-node : ∀ {n} → Trie n → Trie n → Trie n → Trie (suc n)
chk-trie-node = trie-node

chk-fullTrie : ∀ n → Trie n
chk-fullTrie = fullTrie

chk-trie4 : Trie 4
chk-trie4 = trie4

chk-trie-step : ∀ {n} → Trit → Trie (suc n) → Trie n
chk-trie-step = trie-step

chk-trie-walk : ∀ k n → Vec Trit k → Trie (k + n) → Trie n
chk-trie-walk = trie-walk

chk-trie-walk-full : ∀ k n (p : Vec Trit k) → trie-walk k n p (fullTrie (k + n)) ≡ fullTrie n
chk-trie-walk-full = trie-walk-full

chk-trie4-leaf : (p : Vec Trit 4) → trie-walk 4 zero p trie4 ≡ trie-leaf
chk-trie4-leaf = trie4-leaf

chk-trie-unique : ∀ n (t : Trie n) → t ≡ fullTrie n
chk-trie-unique = trie-unique

chk-TriePath : ℕ → Set
chk-TriePath = TriePath

chk-code : ∀ k → TriePath k → Fin (3 ^ k)
chk-code = code

chk-code₁ : TriePath 1 → Fin 3
chk-code₁ = code₁

chk-code₂ : TriePath 2 → Fin 9
chk-code₂ = code₂

chk-code₃ : TriePath 3 → Fin 27
chk-code₃ = code₃

chk-code₄ : TriePath 4 → Fin 81
chk-code₄ = code₄

chk-leaf-of : Fin 81 → TriePath 4
chk-leaf-of = leaf-of

chk-leaf-of-code₄ : ∀ p → leaf-of (code₄ p) ≡ p
chk-leaf-of-code₄ = leaf-of-code₄

chk-code₄-leaf-of : ∀ k → code₄ (leaf-of k) ≡ k
chk-code₄-leaf-of = code₄-leaf-of

chk-path-code-injective : ∀ k (p q : TriePath k) → code k p ≡ code k q → p ≡ q
chk-path-code-injective = path-code-injective

chk-lin-split : ∀ k n (p : Vec Trit k) (r : Vec Trit n) → lin (k + n) (p ++ r) ≡ lin k p * 3 ^ n + lin n r
chk-lin-split = lin-split

chk-code-compose-ℕ : ∀ k n (p : Vec Trit k) (r : Vec Trit n) → toℕ (vec→fin (k + n) (p ++ r)) ≡ toℕ (vec→fin k p) * 3 ^ n + toℕ (vec→fin n r)
chk-code-compose-ℕ = code-compose-ℕ

chk-≡-combine : ∀ {m n} (i : Fin m) (j : Fin n) (x : Fin (m * n)) → toℕ x ≡ toℕ i * n + toℕ j → x ≡ combine i j
chk-≡-combine = ≡-combine

chk-combine-fzero : ∀ (d : Trit) → toℕ (combine (tritToFin3 d) (fzero {zero})) ≡ toℕ (tritToFin3 d)
chk-combine-fzero = combine-fzero

chk-vec→fin-suc : ∀ (d : Trit) → vec→fin 1 (d ∷ []) ≡ tritToFin3 d
chk-vec→fin-suc = vec→fin-suc

chk-code-split-1+1 : ∀ (x d : Trit) → vec→fin 2 ((x ∷ []) ++ (d ∷ [])) ≡ combine (vec→fin 1 (x ∷ [])) (tritToFin3 d)
chk-code-split-1+1 = code-split-1+1

chk-code-split-2+1 : ∀ (p : Vec Trit 2) (d : Trit) → vec→fin 3 (p ++ (d ∷ [])) ≡ combine (vec→fin 2 p) (tritToFin3 d)
chk-code-split-2+1 = code-split-2+1

chk-code-split-3+1 : ∀ (p : Vec Trit 3) (d : Trit) → vec→fin 4 (p ++ (d ∷ [])) ≡ combine (vec→fin 3 p) (tritToFin3 d)
chk-code-split-3+1 = code-split-3+1

chk-code-split-1+3 : ∀ (x : Trit) (r : Vec Trit 3) → vec→fin 4 ((x ∷ []) ++ r) ≡ combine (tritToFin3 x) (vec→fin 3 r)
chk-code-split-1+3 = code-split-1+3

chk-code-split-3+3 : ∀ (p r : Vec Trit 3) → vec→fin 6 (p ++ r) ≡ combine (vec→fin 3 p) (vec→fin 3 r)
chk-code-split-3+3 = code-split-3+3

chk-code-split-4+2 : ∀ (p : Vec Trit 4) (r : Vec Trit 2) → vec→fin 6 (p ++ r) ≡ combine (vec→fin 4 p) (vec→fin 2 r)
chk-code-split-4+2 = code-split-4+2

chk-trit≤2 : ∀ x → tritToℕ x ≤ 2
chk-trit≤2 = trit≤2

chk-lin-bound : ∀ n (v : Vec Trit n) → lin n v < 3 ^ n
chk-lin-bound = lin-bound

chk-prefix-lower : ∀ k m (p : Vec Trit k) (r : Vec Trit m) → lin k p * 3 ^ m ≤ lin (k + m) (p ++ r)
chk-prefix-lower = prefix-lower

chk-prefix-upper : ∀ k m (p : Vec Trit k) (r : Vec Trit m) → lin (k + m) (p ++ r) < suc (lin k p) * 3 ^ m
chk-prefix-upper = prefix-upper

chk-prefix-cover : ∀ k m (p : Vec Trit k) (j : Fin (3 ^ m)) → lin (k + m) (p ++ (fin→vec m j)) ≡ lin k p * 3 ^ m + toℕ j
chk-prefix-cover = prefix-cover

chk-prefix-separate : ∀ k m (p q : Vec Trit k) (r s : Vec Trit m) → p ++ r ≡ q ++ s → p ≡ q
chk-prefix-separate = prefix-separate

chk-prefix-separate′ : ∀ k m (p q : Vec Trit k) (r s : Vec Trit m) → p ≢ q → p ++ r ≢ q ++ s
chk-prefix-separate′ = prefix-separate′

chk-pathToGF : TriePath 3 → GF27
chk-pathToGF = pathToGF

chk-gfToPath : GF27 → TriePath 3
chk-gfToPath = gfToPath

chk-pathToGF-gfToPath : ∀ g → pathToGF (gfToPath g) ≡ g
chk-pathToGF-gfToPath = pathToGF-gfToPath

chk-gfToPath-pathToGF : ∀ p → gfToPath (pathToGF p) ≡ p
chk-gfToPath-pathToGF = gfToPath-pathToGF

chk-toState27 : TriePath 3 → State27
chk-toState27 = toState27

chk-toPath3 : State27 → TriePath 3
chk-toPath3 = toPath3

chk-toState27-toPath3 : ∀ s → toState27 (toPath3 s) ≡ s
chk-toState27-toPath3 = toState27-toPath3

chk-toPath3-toState27 : ∀ p → toPath3 (toState27 p) ≡ p
chk-toPath3-toState27 = toPath3-toState27

chk-code₃-st27 : ∀ p → st27-code (toState27 p) ≡ code₃ p
chk-code₃-st27 = code₃-st27

chk-lin3-lin27 : ∀ p → lin 3 p ≡ lin27 (toState27 p)
chk-lin3-lin27 = lin3-lin27

chk-level₄ : ∀ (p : TriePath 3) (d : Trit) → vec→fin 4 (p ++ (d ∷ [])) ≡ combine (st27-code (toState27 p)) (tritToFin3 d)
chk-level₄ = level₄

chk-st81-code-trie : ∀ q → st81-code (high4→st81 q) ≡ code₄ q
chk-st81-code-trie = st81-code-trie

chk-lin4-lin81 : ∀ q → lin81 (high4→st81 q) ≡ lin 4 q
chk-lin4-lin81 = lin4-lin81

chk-front3 : Vec Trit 4 → TriePath 3
chk-front3 = front3

chk-last4 : Vec Trit 4 → Trit
chk-last4 = last4

chk-bracketings-agree : ∀ q → combine (st27-code (toState27 (front3 q))) (tritToFin3 (last4 q)) ≡ st81-code (high4→st81 q)
chk-bracketings-agree = bracketings-agree


-- ===== §0 Fin 3 的三个值（带类型标注，下标由类型定） =====
i₀ : Fin 3
i₀ = fzero

i₁ : Fin 3
i₁ = fsuc fzero

i₂ : Fin 3
i₂ = fsuc (fsuc fzero)

-- ===== §2a 寻址 =====
inst-trie-step-2 : trie-step T₂ (fullTrie 2) ≡ fullTrie 1
inst-trie-step-2 = refl

inst-trie-step-0 : trie-step T₀ (fullTrie 4) ≡ fullTrie 3
inst-trie-step-0 = refl

inst-trie-walk-22 : trie-walk 2 2 (T₁ ∷ T₀ ∷ []) trie4 ≡ fullTrie 2
inst-trie-walk-22 = refl

inst-trie-walk-13 : trie-walk 1 3 (T₁ ∷ []) trie4 ≡ fullTrie 3
inst-trie-walk-13 = refl

inst-trie-walk-leaf : trie-walk 4 zero (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ []) trie4 ≡ trie-leaf
inst-trie-walk-leaf = refl

inst-trie-unique-4 : trie-unique 4 trie4 ≡ refl
inst-trie-unique-4 = refl

-- ===== §2b 编码：各层与 Fin 81 =====
q : TriePath 4
q = T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ []

p3 : TriePath 3
p3 = T₁ ∷ T₀ ∷ T₂ ∷ []

k34 : Fin 81
k34 = combine {3} {27} i₁ (combine {3} {9} i₀ (combine {3} {3} i₂ (i₁)))

inst-code₁ : code₁ (T₁ ∷ []) ≡ i₁
inst-code₁ = refl

inst-code₂ : code₂ (T₁ ∷ T₀ ∷ []) ≡ combine {3} {3} i₁ (i₀)
inst-code₂ = refl

inst-code₃ : code₃ (T₁ ∷ T₀ ∷ T₂ ∷ []) ≡ combine {3} {9} i₁ (combine {3} {3} i₀ (i₂))
inst-code₃ = refl

inst-leaf-of : leaf-of (code₄ q) ≡ q
inst-leaf-of = refl

inst-code₄-leaf-of : code₄ (leaf-of k34) ≡ k34
inst-code₄-leaf-of = refl

inst-toℕ-code₄ : toℕ (code₄ q) ≡ 34
inst-toℕ-code₄ = refl

inst-toℕ-code₃ : toℕ (code₃ p3) ≡ 11
inst-toℕ-code₃ = refl

inst-lin3-lin27 : lin 3 p3 ≡ lin27 (toState27 p3)
inst-lin3-lin27 = refl

inst-lin4-lin81 : lin81 (high4→st81 q) ≡ lin 4 q
inst-lin4-lin81 = refl

-- ===== §2c 前缀分解律的实例（Fin 级） =====
inst-code-split-3+1 : vec→fin 4 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ []) ≡ combine (code₃ p3) (tritToFin3 T₁)
inst-code-split-3+1 = refl

inst-code-split-1+3 : vec→fin 4 (T₁ ∷ T₁ ∷ T₀ ∷ T₂ ∷ []) ≡ combine (tritToFin3 T₁) (code₃ p3)
inst-code-split-1+3 = refl

inst-code-split-3+3 : vec→fin 6 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ T₀ ∷ T₂ ∷ []) ≡ combine (code₃ p3) (code₃ p3)
inst-code-split-3+3 = refl

inst-code-split-4+2 : vec→fin 6 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ T₂ ∷ T₁ ∷ []) ≡ combine (code₄ q) (vec→fin 2 (T₂ ∷ T₁ ∷ []))
inst-code-split-4+2 = refl

inst-lin-split-1021 : lin 4 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ []) ≡ 34
inst-lin-split-1021 = refl

-- ===== §2d 前缀下面是哪一段：类型归约后的断言 =====
inst-lin-bound-21 : lin 2 (T₂ ∷ T₁ ∷ []) < 9
inst-lin-bound-21 = lin-bound 2 (T₂ ∷ T₁ ∷ [])

inst-prefix-lower-1021 : 27 ≤ lin 4 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ [])
inst-prefix-lower-1021 = prefix-lower 2 2 (T₁ ∷ T₀ ∷ []) (T₂ ∷ T₁ ∷ [])

inst-prefix-upper-1021 : lin 4 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ []) < 36
inst-prefix-upper-1021 = prefix-upper 2 2 (T₁ ∷ T₀ ∷ []) (T₂ ∷ T₁ ∷ [])

inst-prefix-cover-10 : lin 4 ((T₁ ∷ T₀ ∷ []) ++ (fin→vec 2 (combine {3} {3} i₂ (i₁)))) ≡ 27 + 7
inst-prefix-cover-10 = prefix-cover 2 2 (T₁ ∷ T₀ ∷ []) (combine {3} {3} i₂ (i₁))

inst-prefix-separate : prefix-separate 2 2 (T₁ ∷ T₀ ∷ []) (T₁ ∷ T₀ ∷ []) (T₂ ∷ T₁ ∷ []) (T₂ ∷ T₁ ∷ []) refl ≡ refl
inst-prefix-separate = refl

-- ===== §2e 与 State27 / Fin 81 的桥 =====
inst-toState27 : toState27 p3 ≡ (i₁ , i₀ , i₂)
inst-toState27 = refl

inst-toPath3 : toPath3 (i₁ , i₀ , i₂) ≡ p3
inst-toPath3 = refl

inst-code₃-st27 : st27-code (toState27 p3) ≡ code₃ p3
inst-code₃-st27 = refl

inst-level₄ : vec→fin 4 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ []) ≡ combine (st27-code (toState27 p3)) (tritToFin3 T₁)
inst-level₄ = refl

inst-st81-code-trie : st81-code (high4→st81 q) ≡ code₄ q
inst-st81-code-trie = refl

inst-bracketings-agree : combine (st27-code (toState27 (front3 q))) (tritToFin3 (last4 q)) ≡ st81-code (high4→st81 q)
inst-bracketings-agree = refl

