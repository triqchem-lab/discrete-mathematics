{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Group81
-- 27 状态机的转移群 G = { x ↦ F^k(x) + s | k ∈ Z/3, s ∈ GF(3)³ }，阶 81 = 27 × 3。
--
-- 数学背景
--   State27 = GF(3)³。frob27 是 Frobenius F: x ↦ x³（F³ = id），对加法线性（Logic.FrobInv27）。
--   平移 x ↦ x + s 与 Frobenius 幂合成一个群：
--     (k, s) ∘ (k′, s′) = (k + k′, s + F^k(s′))，单位元 (0, 0)，逆元 (k, s)⁻¹ = (−k, −F^{−k}(s))。
--   坐标步进 stepAt27 j 就是平移 x ↦ x + e_j（step27-add），所以状态机的 5 条转移
--   （恒等、Frobenius、三个坐标步进）都是这个群里的元素。
--
-- 本件
--   1. Fin 3 上的加法群直接用 Synthesis.Representation.Fin3Semiring 的 add3 / neg3
--      和它已证的律（该模块头注自称「GF(3) 运算的公共底座」），不另写表；
--      本件只补一条左逆元 add3-invˡ（库里只有右逆元 neg3-inv）。
--   2. frobPow k = F^k（k = 0, 1, 2）：frobPow-add / -neg / -origin / -comp（F^k ∘ F^k′ = F^(k+k′)）。
--   3. P81 = Fin 3 × State27 上的群 _⊙p_ 与五条律 ★ ⊙p-assoc / identityˡ / ʳ / inverseˡ / ʳ。
--   4. 经 Fin 81 ≅ P81 搬到 FinGroup 81：★ G81（五条律 ★ ⊙81-assoc / …）。
--   5. ★ A81 : Action G81 (Fin 27)（状态编码上的自然作用）；
--      ★ orbit81-all：传递——把原点送到 x 的群元就是「纯平移 x」。
--   6. ★ numOrbits-of-states : 轨道数 ≡ 1；★ A81² 与 ★ numOrbits-of-cells : 729 个格子的
--      对角作用轨道数 ≡ 11。轨道数用库里的 numOrbitsOf（Algebra.GroupTheory.BurnsideMain，
--      定义为 OrbitPart.numOrbits），内核对闭项直接归约。
--   7. ★ step27-add：状态机的坐标步进 = 平移 x ↦ x + e_j。
--
-- 诚实边界
--   · 轨道数不是这里另写的一份。numOrbitsOf 的依赖闭包经 Algebra.GroupTheory.OrbitPartition
--     → Algebra.Holographic.4320DClosure → Synthesis.Combinatorics.T6：T6 自身有 2 个
--     postulate、3 条 REWRITE 规则，登记在 src/Sovereign/Constitution/README.md 与
--     docs/Postulate审计报告.md。T6 进入这条闭包，只因为可判定搜索 searchFin 放在
--     4320DClosure 里（OrbitPartition 从那里只 import 这一个名字，用在 orbEq-dec 上）。
--     下面的 refl 归约是在这个闭包带入的 REWRITE 规则之下做的。
--   · 轨道数 ≡ 1 / ≡ 11 是对闭项的一次 refl 归约，不是「传递 ⇒ 轨道数 1」的一般引理；
--     传递本身是第 5 条的 orbit81-all。
--   · 没有证「5 条转移生成 G81」（每个群元素都是 e₀、e₁、e₂、F 的字）
--     [直觉·未验证：需要一个可判定的「生成」谓词并对 81 个元素逐一搜索]；
--     也没有把 Reach27 的可达关系与群作用的轨道接起来。
--
-- 复用（先查后写）：Algebra.GroupTheory.Lagrange 的 FinGroup、OrbitStabilizer 的 Action、
--   BurnsideMain 的 numOrbitsOf（库内 BurnsideCriterion / BurnsideNecklace / BurnsideInstance /
--   NecklaceInvariance / ActionIsomorphism 也是从 BurnsideMain import 它）；
--   Synthesis.Representation.Fin3Semiring 的 add3 / neg3 / add3-assoc / add3-idˡ / add3-idʳ /
--   neg3-inv / neg3-invol；stdlib 的 combine / remQuot 及其往返、all?；Logic 这一支的
--   add27 群律、frob27-add / -neg / -origin27、frob27³、State27 编解码。
-- 本件自身 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Group81 where

open import Data.Fin
  using (Fin; combine; remQuot)
  renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties
  using (remQuot-combine; combine-remQuot; all?; _≟_)
open import Data.Product using (_×_; _,_; proj₁; proj₂; uncurry)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; trans; cong; cong₂; sym)

open import Sovereign.Algebra.GroupTheory.BurnsideMain using (numOrbitsOf)
open import Sovereign.Algebra.GroupTheory.Lagrange using (FinGroup)
open import Sovereign.Algebra.GroupTheory.OrbitStabilizer using (Action)
-- add3 定义在 SL23Cayley；Fin3Semiring 只是把它的律证好（using-import 不转出口，所以分两处引）
open import Sovereign.Synthesis.Representation.Fin3Semiring
  using (neg3; add3-assoc; add3-idˡ; add3-idʳ; neg3-inv; neg3-invol)
open import Sovereign.Synthesis.Representation.SL23Cayley using (add3)

open import Sovereign.Logic.State27
  using (State27; st27-code; st27-decode; st27-decode-code; st27-code-decode; decEqState27)
open import Sovereign.Logic.Transition27 using (frob27; frob27³; stepAt27)
open import Sovereign.Logic.Relation27 using (isYes-holds)
open import Sovereign.Logic.Orbit11 using (decAllState27)
open import Sovereign.Logic.TransInv27
  using (origin27; add27; neg27; add27-assoc; add27-identityˡ; add27-identityʳ;
         add27-inverseˡ; add27-inverseʳ)
open import Sovereign.Logic.FrobInv27 using (frob27-add; frob27-neg; frob27-origin27)

--------------------------------------------------------------------------------
-- 1. Fin 3 上的加法群：复用 Fin3Semiring（GF(3) 运算的公共底座）

-- 库里有右逆元 neg3-inv : add3 x (neg3 x) ≡ zero；左逆元经取反对合 neg3-invol 得到。
add3-invˡ : ∀ x → add3 (neg3 x) x ≡ fzero
add3-invˡ x = trans (cong (add3 (neg3 x)) (sym (neg3-invol x))) (neg3-inv (neg3 x))

--------------------------------------------------------------------------------
-- 2. Frobenius 的 k 次迭代
--------------------------------------------------------------------------------

frobPow : Fin 3 → State27 → State27
frobPow fzero s = s
frobPow (fsuc fzero) s = frob27 s
frobPow (fsuc (fsuc fzero)) s = frob27 (frob27 s)

frobPow-add : ∀ k x y → frobPow k (add27 x y) ≡ add27 (frobPow k x) (frobPow k y)
frobPow-add fzero x y = refl
frobPow-add (fsuc fzero) x y = frob27-add x y
frobPow-add (fsuc (fsuc fzero)) x y =
  trans (cong frob27 (frob27-add x y)) (frob27-add (frob27 x) (frob27 y))

frobPow-neg : ∀ k x → frobPow k (neg27 x) ≡ neg27 (frobPow k x)
frobPow-neg fzero x = refl
frobPow-neg (fsuc fzero) x = frob27-neg x
frobPow-neg (fsuc (fsuc fzero)) x =
  trans (cong frob27 (frob27-neg x)) (frob27-neg (frob27 x))

frobPow-origin : ∀ k → frobPow k origin27 ≡ origin27
frobPow-origin fzero = refl
frobPow-origin (fsuc fzero) = frob27-origin27
frobPow-origin (fsuc (fsuc fzero)) =
  trans (cong frob27 frob27-origin27) frob27-origin27

-- F^k ∘ F^k′ = F^(k + k′)（用到 F³ = id）
frobPow-comp : ∀ k k′ x → frobPow (add3 k k′) x ≡ frobPow k (frobPow k′ x)
frobPow-comp fzero k′ x = refl
frobPow-comp (fsuc fzero) fzero x = refl
frobPow-comp (fsuc fzero) (fsuc fzero) x = refl
frobPow-comp (fsuc fzero) (fsuc (fsuc fzero)) x = sym (frob27³ x)
frobPow-comp (fsuc (fsuc fzero)) fzero x = refl
frobPow-comp (fsuc (fsuc fzero)) (fsuc fzero) x = sym (frob27³ x)
frobPow-comp (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) x = sym (cong frob27 (frob27³ x))

--------------------------------------------------------------------------------
-- 3. P81 = Fin 3 × State27 上的群：(k, s) ⊙ (k′, s′) = (k + k′, s + F^k(s′))
--------------------------------------------------------------------------------

P81 : Set
P81 = Fin 3 × State27

-- 对上的同余：类型写全，不给 _,_ 的隐参数留未解元变量的机会
pair-cong : ∀ {k k′ : Fin 3} {s s′ : State27} → k ≡ k′ → s ≡ s′ → (k , s) ≡ (k′ , s′)
pair-cong refl refl = refl

infixl 7 _⊙p_

_⊙p_ : P81 → P81 → P81
(k , s) ⊙p (k′ , s′) = (add3 k k′ , add27 s (frobPow k s′))

εp : P81
εp = fzero , origin27

invp : P81 → P81
invp (k , s) = neg3 k , neg27 (frobPow (neg3 k) s)

⊙p-assoc : ∀ p q r → (p ⊙p q) ⊙p r ≡ p ⊙p (q ⊙p r)
⊙p-assoc (k , s) (k′ , s′) (k″ , s″) =
  pair-cong (add3-assoc k k′ k″) state
  where
  state :
    add27 (add27 s (frobPow k s′)) (frobPow (add3 k k′) s″) ≡
    add27 s (frobPow k (add27 s′ (frobPow k′ s″)))
  state =
    trans (cong (λ w → add27 (add27 s (frobPow k s′)) w) (frobPow-comp k k′ s″))
          (trans (add27-assoc s (frobPow k s′) (frobPow k (frobPow k′ s″)))
                 (cong (λ w → add27 s w)
                       (sym (frobPow-add k s′ (frobPow k′ s″)))))

⊙p-identityˡ : ∀ p → εp ⊙p p ≡ p
⊙p-identityˡ (k , s) = pair-cong refl (add27-identityˡ s)

⊙p-identityʳ : ∀ p → p ⊙p εp ≡ p
⊙p-identityʳ (k , s) =
  pair-cong (add3-idʳ k)
            (trans (cong (λ w → add27 s w) (frobPow-origin k)) (add27-identityʳ s))

⊙p-inverseˡ : ∀ p → invp p ⊙p p ≡ εp
⊙p-inverseˡ (k , s) =
  pair-cong (add3-invˡ k) (add27-inverseˡ (frobPow (neg3 k) s))

⊙p-inverseʳ : ∀ p → p ⊙p invp p ≡ εp
⊙p-inverseʳ (k , s) =
  pair-cong (neg3-inv k) state
  where
  state : add27 s (frobPow k (neg27 (frobPow (neg3 k) s))) ≡ origin27
  state =
    trans (cong (λ w → add27 s w)
                 (trans (frobPow-neg k (frobPow (neg3 k) s))
                        (cong neg27 (sym (frobPow-comp k (neg3 k) s)))))
          (trans (cong (λ w → add27 s w)
                       (cong neg27 (cong (λ z → frobPow z s) (neg3-inv k))))
                 (add27-inverseʳ s))

--------------------------------------------------------------------------------
-- 4. 搬到 Fin 81（stdlib 的 combine / remQuot 给出 Fin 81 ≅ Fin 3 × Fin 27）
--------------------------------------------------------------------------------

reP : Fin 81 → P81
reP g = proj₁ (remQuot {m = 3} 27 g) , st27-decode (proj₂ (remQuot {m = 3} 27 g))

mkP : P81 → Fin 81
mkP (k , s) = combine k (st27-code s)

-- combine 的两个分量与 uncurry combine 在变量上只差一次对上的模式匹配。
comb-proj : ∀ {m n} (p : Fin m × Fin n) → combine {n = n} (proj₁ p) (proj₂ p) ≡ uncurry combine p
comb-proj (i , j) = refl

reP-mkP : ∀ p → reP (mkP p) ≡ p
reP-mkP (k , s) =
  pair-cong (cong proj₁ (remQuot-combine k (st27-code s)))
            (trans (cong st27-decode (cong proj₂ (remQuot-combine k (st27-code s))))
                   (st27-decode-code s))

mkP-reP : ∀ g → mkP (reP g) ≡ g
mkP-reP g =
  trans (cong (λ (c : Fin 27) → combine (proj₁ (remQuot {m = 3} 27 g)) c)
              (st27-code-decode (proj₂ (remQuot {m = 3} 27 g))))
        (trans (comb-proj (remQuot {m = 3} 27 g)) (combine-remQuot 27 g))

reP-inj : ∀ g h → reP g ≡ reP h → g ≡ h
reP-inj g h e = trans (sym (mkP-reP g)) (trans (cong mkP e) (mkP-reP h))

infixl 7 _⊙81_

_⊙81_ : Fin 81 → Fin 81 → Fin 81
g ⊙81 h = mkP (reP g ⊙p reP h)

ε81 : Fin 81
ε81 = mkP εp

inv81 : Fin 81 → Fin 81
inv81 g = mkP (invp (reP g))

-- 编码前后的对照
⊙81-mkP : ∀ p q → mkP p ⊙81 mkP q ≡ mkP (p ⊙p q)
⊙81-mkP p q = cong₂ (λ a b → mkP (a ⊙p b)) (reP-mkP p) (reP-mkP q)

⊙81-reP : ∀ g h → reP (g ⊙81 h) ≡ reP g ⊙p reP h
⊙81-reP g h =
  trans (cong₂ (λ a b → reP (a ⊙81 b)) (sym (mkP-reP g)) (sym (mkP-reP h)))
        (trans (cong (λ w → reP w) (⊙81-mkP (reP g) (reP h)))
               (reP-mkP (reP g ⊙p reP h)))

ε81-reP : reP ε81 ≡ εp
ε81-reP = reP-mkP εp

inv81-reP : ∀ g → reP (inv81 g) ≡ invp (reP g)
inv81-reP g = reP-mkP (invp (reP g))

-- ★ 五条群律（都化成 P81 上的等式）
⊙81-assoc : ∀ g h i → (g ⊙81 h) ⊙81 i ≡ g ⊙81 (h ⊙81 i)
⊙81-assoc g h i =
  reP-inj _ _ (
    trans (⊙81-reP (g ⊙81 h) i)
          (trans (cong (λ p → p ⊙p reP i) (⊙81-reP g h))
                 (trans (⊙p-assoc (reP g) (reP h) (reP i))
                        (trans (cong (λ p → reP g ⊙p p) (sym (⊙81-reP h i)))
                               (sym (⊙81-reP g (h ⊙81 i)))))))

⊙81-identityˡ : ∀ g → ε81 ⊙81 g ≡ g
⊙81-identityˡ g =
  reP-inj _ _ (
    trans (⊙81-reP ε81 g)
          (trans (cong (λ p → p ⊙p reP g) ε81-reP)
                 (⊙p-identityˡ (reP g))))

⊙81-identityʳ : ∀ g → g ⊙81 ε81 ≡ g
⊙81-identityʳ g =
  reP-inj _ _ (
    trans (⊙81-reP g ε81)
          (trans (cong (λ p → reP g ⊙p p) ε81-reP)
                 (⊙p-identityʳ (reP g))))

⊙81-inverseˡ : ∀ g → inv81 g ⊙81 g ≡ ε81
⊙81-inverseˡ g =
  reP-inj _ _ (
    trans (⊙81-reP (inv81 g) g)
          (trans (cong (λ p → p ⊙p reP g) (inv81-reP g))
                 (trans (⊙p-inverseˡ (reP g)) (sym ε81-reP))))

⊙81-inverseʳ : ∀ g → g ⊙81 (inv81 g) ≡ ε81
⊙81-inverseʳ g =
  reP-inj _ _ (
    trans (⊙81-reP g (inv81 g))
          (trans (cong (λ p → reP g ⊙p p) (inv81-reP g))
                 (trans (⊙p-inverseʳ (reP g)) (sym ε81-reP))))

-- ★ 转移群：81 阶，载体 Fin 81
G81 : FinGroup 81
G81 = record
  { _⊙_ = _⊙81_
  ; ε = ε81
  ; inv = inv81
  ; assoc = ⊙81-assoc
  ; identityˡ = ⊙81-identityˡ
  ; identityʳ = ⊙81-identityʳ
  ; inverseˡ = ⊙81-inverseˡ
  ; inverseʳ = ⊙81-inverseʳ
  }

--------------------------------------------------------------------------------
-- 5. 在 27 个状态上的作用
--------------------------------------------------------------------------------

actp : P81 → State27 → State27
actp p x = add27 (proj₂ p) (frobPow (proj₁ p) x)

actp-ε : ∀ x → actp εp x ≡ x
actp-ε x = add27-identityˡ x

actp-⊙ : ∀ p q x → actp (p ⊙p q) x ≡ actp p (actp q x)
actp-⊙ (k , s) (k′ , s′) x =
  trans (cong₂ add27 refl (frobPow-comp k k′ x))
        (trans (add27-assoc s (frobPow k s′) (frobPow k (frobPow k′ x)))
               (cong (λ w → add27 s w) (sym (frobPow-add k s′ (frobPow k′ x)))))

act81 : Fin 81 → Fin 27 → Fin 27
act81 g x = st27-code (actp (reP g) (st27-decode x))

act81-ε : ∀ x → act81 ε81 x ≡ x
act81-ε x =
  trans (cong (λ p → st27-code (actp p (st27-decode x))) ε81-reP)
        (trans (cong st27-code (actp-ε (st27-decode x)))
               (st27-code-decode x))

act81-⊙ : ∀ g h x → act81 (g ⊙81 h) x ≡ act81 g (act81 h x)
act81-⊙ g h x =
  trans (cong (λ p → st27-code (actp p (st27-decode x))) (⊙81-reP g h))
        (trans (cong st27-code (actp-⊙ (reP g) (reP h) (st27-decode x)))
               (sym (cong (λ w → st27-code (actp (reP g) w))
                          (st27-decode-code (actp (reP h) (st27-decode x))))))

-- ★ 群作用
A81 : Action G81 (Fin 27)
A81 = record { _·_ = act81 ; ·-ε = act81-ε ; ·-⊙ = act81-⊙ }

-- ★ 传递：把原点送到 x 的群元就是「纯平移 x」（k = 0，s = x）
orbit81-all : ∀ x → act81 (mkP (fzero , st27-decode x)) (st27-code origin27) ≡ x
orbit81-all x =
  trans (cong (λ p → st27-code (actp p (st27-decode (st27-code origin27))))
              (reP-mkP (fzero , st27-decode x)))
        (trans (cong (λ w → st27-code (add27 (st27-decode x) w))
                     (st27-decode-code origin27))
               (trans (cong st27-code (add27-identityʳ (st27-decode x)))
                      (st27-code-decode x)))

--------------------------------------------------------------------------------
-- 6. 轨道数（复用 Algebra.GroupTheory 的 numOrbitsOf，不另写）

-- ★ 27 个状态在转移群作用下只有 1 条轨道（内核对闭项直接归约）
numOrbits-of-states : numOrbitsOf G81 A81 ≡ 1
numOrbits-of-states = refl

--------------------------------------------------------------------------------
-- 7. 729 个格子上的对角作用：(s, t) ↦ (g · s, g · t)
--------------------------------------------------------------------------------

reC : Fin 729 → Fin 27 × Fin 27
-- remQuot 的第一个因子是隐参数，从 Fin 729 反解不出来，显式给 {m = 27}
reC c = remQuot {m = 27} 27 c

mkC : Fin 27 × Fin 27 → Fin 729
mkC (a , b) = combine a b

mkC-proj : ∀ p → mkC p ≡ combine (proj₁ p) (proj₂ p)
mkC-proj (a , b) = refl

reC-mkC : ∀ p → reC (mkC p) ≡ p
reC-mkC (a , b) = remQuot-combine a b

mkC-reC : ∀ c → mkC (reC c) ≡ c
mkC-reC c =
  trans (mkC-proj (reC c)) (combine-remQuot {n = 27} 27 c)

infixl 8 _·²_

_·²_ : Fin 81 → Fin 729 → Fin 729
g ·² c = mkC (act81 g (proj₁ (reC c)) , act81 g (proj₂ (reC c)))

·²-ε : ∀ c → ε81 ·² c ≡ c
·²-ε c =
  trans (cong₂ (λ (a b : Fin 27) → mkC (a , b))
               (act81-ε (proj₁ (reC c))) (act81-ε (proj₂ (reC c))))
        (mkC-reC c)

·²-⊙ : ∀ g h c → (g ⊙81 h) ·² c ≡ g ·² (h ·² c)
·²-⊙ g h c =
  trans (cong₂ (λ (a b : Fin 27) → mkC (a , b))
               (act81-⊙ g h (proj₁ (reC c))) (act81-⊙ g h (proj₂ (reC c))))
        (sym (cong (λ (q : Fin 27 × Fin 27) → mkC (act81 g (proj₁ q) , act81 g (proj₂ q)))
                   (reC-mkC (act81 h (proj₁ (reC c)) , act81 h (proj₂ (reC c))))))

-- ★ 对角作用
A81² : Action G81 (Fin 729)
A81² = record { _·_ = _·²_ ; ·-ε = ·²-ε ; ·-⊙ = ·²-⊙ }

-- ★ 729 个格子在转移群的对角作用下有 11 条轨道（内核对闭项直接归约）
numOrbits-of-cells : numOrbitsOf G81 A81² ≡ 11
numOrbits-of-cells = refl

--------------------------------------------------------------------------------
-- 8. 状态机的坐标步进 = 平移 x ↦ x + e_j
--------------------------------------------------------------------------------

-- BEGIN unit27 (generated)
unit27 : Fin 3 → State27
unit27 fzero = (fsuc fzero) , fzero , fzero
unit27 (fsuc fzero) = fzero , (fsuc fzero) , fzero
unit27 (fsuc (fsuc fzero)) = fzero , fzero , (fsuc fzero)
-- END unit27 (generated)

-- ★ stepAt27 j s = s + e_j（内核对 3 × 27 个 (j, s) 逐个判定）
step27-add : ∀ j s → stepAt27 j s ≡ add27 s (unit27 j)
step27-add =
  isYes-holds
    (all? λ j →
      decAllState27
        (λ s → stepAt27 j s ≡ add27 s (unit27 j))
        (λ s → decEqState27 (stepAt27 j s) (add27 s (unit27 j))))
    refl
