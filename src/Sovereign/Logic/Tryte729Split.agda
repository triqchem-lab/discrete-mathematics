{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Tryte729Split
-- 6 trit 的 Tryte（729 态）的 4+2 拆分与进位链：729 = 81 × 9，首 = 高 4 trit，赞 = 低 2 trit。
--
-- 数学背景：6 trit 的数字串 Tryte₆ = Vec Trit 6（Trit 取 Base.Trit，与 Logic 一线一致）有 3⁶ = 729 态。
--   库里另有两个同名类型，都不用：Application.Algebra.Tryte.Tryte 是同一个 Vec Trit 6，但在上层，Logic 不反向依赖；
--   Foundation.Base.Tryte 用的是 Foundation.Base 自己定义的 Trit，是另一个类型。把 6 位数字大头在前读（头一位是最高位），
-- 高 4 位（方、州、部、家）是 0..80 的「首」，低 2 位（表、赞）是 0..8 的「赞」，9·首 + 赞 = 0..728。
-- 这就是 729 = 3⁴ × 3² 的 4+2 字段拆分：split729 用 stdlib 的 Fin 乘积双射（remQuot 9），往返是结构证明。
-- 本模块只做编码与寻址的结构（首、赞、方州部家表赞只是字段的读法），不带任何语义。
--
-- 与 TriRV 的关系（2026-12-17 读 trirv 仓库的记录：README、cc/cc_backend.py 的 WORD_TRYTES、cc/musl.c、
-- docs/DECISIONS.md、isa/isa.py）：TriRV 的字是 45 trit = 9 个 5-trit tryte，指令是 20 trit；
-- 它的决策记录明确不采用 21-trit 字与 6-trit tryte。所以这里的 6-trit 单元与 4+2 拆分是本库 Tryte 的
-- 编码结构，不是 TriRV 的 ABI 单元，不能直接当作 TriRV 的字段边界。
--
-- 本模块的定义与定理：
--   State9 / State81、lin9 / lin81、st9-code / st9-decode、st81-code / st81-decode（往返）
--   ★ vec→fin / fin→vec：任意长度的 Trit 串 ↔ Fin (3^n)（往返）；★ toℕ-vec→fin（编码 = 位置读数 lin）
--   ★★ split729 / join729：Fin 729 ↔ State81 × State9（往返）
--   Tryte₆ = Vec Trit 6；trite→fin / fin→trite：Tryte₆ ↔ Fin 729（往返）；front4 / back2 / join6（Tryte₆ 的 4+2 切分，往返）
--   vec→T6 / T6→vec（Trit 串 ↔ T6Vec n，往返）；★ trite→T6-pair（与 BridgeT6State27 的拆分一致）
--   incT / ripple：进位链；inc9 / inc81 / inc-split / inc729；incTryte
--   ★★ split-trite / inc9-toℕ / inc81-toℕ / inc729-toℕ / incTryte-inc729 / pair27-trite / inc729-toℕᶠ：
--     在 Logic.Tryte729Table（状态空间穷尽枚举，机器生成）
-- 0 postulate / 0 洞 / 0 REWRITE 规则。
module Sovereign.Logic.Tryte729Split where

open import Data.Bool using (Bool; false; true)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Fin using (Fin; combine; remQuot; toℕ)
  renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot; toℕ-combine)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_; _++_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Sovereign.Base.Trit
  using (Trit; T₀; T₁; T₂; tritToℕ; tritToFin3; fin3ToTrit; tr-to-f3-to-tr; f3-to-tr-to-f3)
open import Sovereign.Synthesis.Homotopy.T6CayleyVec using (T6Vec)
open import Sovereign.Logic.BridgeT6State27 using (t6Vec6-to-pair27)
open import Sovereign.Logic.State27
  using (State27; lin27; st27-code; st27-decode; st27-decode-code; st27-code-decode; st27-lin27-toℕ)

------------------------------------------------------------------------
-- §1 低 2 trit 与高 4 trit 的状态空间（写法同 State27）
------------------------------------------------------------------------

-- 赞：两个 Fin 3（表、赞）
State9 : Set
State9 = Fin 3 × Fin 3

-- 首：方，加上 (州、部、家)（State27）
State81 : Set
State81 = Fin 3 × State27

lin9 : State9 → ℕ
lin9 (x , y) = 3 * toℕ x + toℕ y

lin81 : State81 → ℕ
lin81 (a , s) = 27 * toℕ a + lin27 s

st9-code : State9 → Fin 9
st9-code (x , y) = combine x y

st9-decode : Fin 9 → State9
st9-decode = remQuot {3} 3

st81-code : State81 → Fin 81
st81-code (a , s) = combine a (st27-code s)

st81-decode : Fin 81 → State81
st81-decode k = (proj₁ q , st27-decode (proj₂ q))
  where
  q = remQuot {3} 27 k

toℕ-st9-code : ∀ s → toℕ (st9-code s) ≡ lin9 s
toℕ-st9-code (x , y) = toℕ-combine x y

toℕ-st81-code : ∀ s → toℕ (st81-code s) ≡ lin81 s
toℕ-st81-code (a , s) =
  trans (toℕ-combine a (st27-code s)) (cong (λ z → 27 * toℕ a + z) (sym (st27-lin27-toℕ s)))

st9-decode-code : ∀ s → st9-decode (st9-code s) ≡ s
st9-decode-code (x , y) = remQuot-combine {n = 3} {k = 3} x y

st81-decode-code : ∀ s → st81-decode (st81-code s) ≡ s
st81-decode-code (a , s) =
  trans (cong (λ z → proj₁ z , st27-decode (proj₂ z))
              (remQuot-combine {n = 3} {k = 27} a (st27-code s)))
        (cong (λ z → (a , z)) (st27-decode-code s))

st9-code-decode : ∀ k → st9-code (st9-decode k) ≡ k
st9-code-decode k = combine-remQuot {n = 3} 3 k

st81-code-decode : ∀ k → st81-code (st81-decode k) ≡ k
st81-code-decode k =
  trans (cong (λ z → combine (proj₁ q) z) (st27-code-decode (proj₂ q)))
        (combine-remQuot {n = 3} 27 k)
  where
  q = remQuot {3} 27 k

------------------------------------------------------------------------
-- §2 Trit 串 ↔ Fin (3^n)：位置编码（State27 的 st27-code 推广到任意长度）
------------------------------------------------------------------------

-- 大头在前：头一位乘 3^n
vec→fin : ∀ n → Vec Trit n → Fin (3 ^ n)
vec→fin zero [] = fzero
vec→fin (suc n) (x ∷ xs) = combine (tritToFin3 x) (vec→fin n xs)

fin→vec : ∀ n → Fin (3 ^ n) → Vec Trit n
fin→vec zero k = []
fin→vec (suc n) k = fin3ToTrit (proj₁ q) ∷ fin→vec n (proj₂ q)
  where
  q = remQuot {3} (3 ^ n) k

fin→vec-vec→fin : ∀ n (v : Vec Trit n) → fin→vec n (vec→fin n v) ≡ v
fin→vec-vec→fin zero [] = refl
fin→vec-vec→fin (suc n) (x ∷ xs) =
  trans (cong (λ z → fin3ToTrit (proj₁ z) ∷ fin→vec n (proj₂ z))
              (remQuot-combine {n = 3} {k = 3 ^ n} (tritToFin3 x) (vec→fin n xs)))
        (cong₂ (λ a as → a ∷ as) (tr-to-f3-to-tr x) (fin→vec-vec→fin n xs))

vec→fin-fin→vec : ∀ n (k : Fin (3 ^ n)) → vec→fin n (fin→vec n k) ≡ k
vec→fin-fin→vec zero fzero = refl
vec→fin-fin→vec (suc n) k =
  trans (cong (λ z → combine z (vec→fin n (fin→vec n (proj₂ q)))) (f3-to-tr-to-f3 (proj₁ q)))
    (trans (cong (λ z → combine (proj₁ q) z) (vec→fin-fin→vec n (proj₂ q)))
           (combine-remQuot {n = 3} (3 ^ n) k))
  where
  q = remQuot {3} (3 ^ n) k

-- 位置读数：第 i 位（从 0 数）乘 3^(n-1-i)
lin : ∀ n → Vec Trit n → ℕ
lin zero [] = zero
lin (suc n) (x ∷ xs) = 3 ^ n * tritToℕ x + lin n xs

toℕ-tritToFin3 : ∀ x → toℕ (tritToFin3 x) ≡ tritToℕ x
toℕ-tritToFin3 T₀ = refl
toℕ-tritToFin3 T₁ = refl
toℕ-tritToFin3 T₂ = refl

-- ★ 编码的数值就是位置读数
toℕ-vec→fin : ∀ n (v : Vec Trit n) → toℕ (vec→fin n v) ≡ lin n v
toℕ-vec→fin zero [] = refl
toℕ-vec→fin (suc n) (x ∷ xs) =
  trans (toℕ-combine (tritToFin3 x) (vec→fin n xs))
    (trans (cong (λ z → 3 ^ n * z + toℕ (vec→fin n xs)) (toℕ-tritToFin3 x))
           (cong (λ z → 3 ^ n * tritToℕ x + z) (toℕ-vec→fin n xs)))

-- 与 State27 的接口：head27 / tail27 把 Tryte₆ 切成两个 State27（§3），两半各自按 st27-code 编码再 combine，
-- 就是整个 6 位的编码——这条是 Tryte729Table 的 pair27-trite（枚举证明；vec→fin 末尾多一个
-- combine _ (vec→fin 0 [])，与 st27-code 不是定义等价，所以不能靠 refl）。

------------------------------------------------------------------------
-- §3 Tryte₆ ↔ Fin 729；Tryte₆ 的 4+2 切分
------------------------------------------------------------------------

Tryte₆ : Set
Tryte₆ = Vec Trit 6

trite→fin : Tryte₆ → Fin 729
trite→fin = vec→fin 6

fin→trite : Fin 729 → Tryte₆
fin→trite = fin→vec 6

lin6 : Tryte₆ → ℕ
lin6 = lin 6

fin→trite-trite→fin : ∀ (t : Tryte₆) → fin→trite (trite→fin t) ≡ t
fin→trite-trite→fin = fin→vec-vec→fin 6

trite→fin-fin→trite : ∀ (k : Fin 729) → trite→fin (fin→trite k) ≡ k
trite→fin-fin→trite = vec→fin-fin→vec 6

toℕ-trite→fin : ∀ (t : Tryte₆) → toℕ (trite→fin t) ≡ lin6 t
toℕ-trite→fin = toℕ-vec→fin 6

-- 高 4 位、低 2 位
High4 : Set
High4 = Vec Trit 4

Low2 : Set
Low2 = Vec Trit 2

front4 : Tryte₆ → High4
front4 (a ∷ b ∷ c ∷ d ∷ _ ∷ _ ∷ []) = a ∷ b ∷ c ∷ d ∷ []

back2 : Tryte₆ → Low2
back2 (_ ∷ _ ∷ _ ∷ _ ∷ e ∷ f ∷ []) = e ∷ f ∷ []

join6 : High4 → Low2 → Tryte₆
join6 (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ []) = a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []

front4-join6 : ∀ hi lo → front4 (join6 hi lo) ≡ hi
front4-join6 (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ []) = refl

back2-join6 : ∀ hi lo → back2 (join6 hi lo) ≡ lo
back2-join6 (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ []) = refl

join6-front4-back2 : ∀ (t : Tryte₆) → join6 (front4 t) (back2 t) ≡ t
join6-front4-back2 (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []) = refl

-- 3+3 切分：前 3 位、后 3 位各按 State27 读（与 BridgeT6State27 的拆分一致，见下面 §3b 的 trite→T6-pair）
head27 : Tryte₆ → State27
head27 (a ∷ b ∷ c ∷ _ ∷ _ ∷ _ ∷ []) = tritToFin3 a , tritToFin3 b , tritToFin3 c

tail27 : Tryte₆ → State27
tail27 (_ ∷ _ ∷ _ ∷ d ∷ e ∷ f ∷ []) = tritToFin3 d , tritToFin3 e , tritToFin3 f

------------------------------------------------------------------------
-- §3b 与 T6Vec 的接口（T6Vec n = Vec (Fin 3) n，见 Synthesis.Homotopy.T6CayleyVec）
------------------------------------------------------------------------

-- Trit 串按位换成 Fin 3；反过来
vec→T6 : ∀ n → Vec Trit n → T6Vec n
vec→T6 n = map tritToFin3

T6→vec : ∀ n → T6Vec n → Vec Trit n
T6→vec n = map fin3ToTrit

T6→vec-vec→T6 : ∀ n (v : Vec Trit n) → T6→vec n (vec→T6 n v) ≡ v
T6→vec-vec→T6 zero [] = refl
T6→vec-vec→T6 (suc n) (x ∷ v) = cong₂ (λ a as → a ∷ as) (tr-to-f3-to-tr x) (T6→vec-vec→T6 n v)

vec→T6-T6→vec : ∀ n (v : T6Vec n) → vec→T6 n (T6→vec n v) ≡ v
vec→T6-T6→vec zero [] = refl
vec→T6-T6→vec (suc n) (x ∷ v) = cong₂ (λ a as → a ∷ as) (f3-to-tr-to-f3 x) (vec→T6-T6→vec n v)

-- ★ 换成 T6Vec 6 再对半拆（BridgeT6State27），等于先按 Trit 对半拆（head27 / tail27）
trite→T6-pair : ∀ (t : Tryte₆) → t6Vec6-to-pair27 (vec→T6 6 t) ≡ (head27 t , tail27 t)
trite→T6-pair (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []) = refl

------------------------------------------------------------------------
-- §4 729 = 81 × 9 的 4+2 拆分
------------------------------------------------------------------------

-- 首 = k / 9，赞 = k % 9
split729 : Fin 729 → State81 × State9
split729 k = (st81-decode (proj₁ q) , st9-decode (proj₂ q))
  where
  q = remQuot {81} 9 k

join729 : State81 × State9 → Fin 729
join729 (hi , lo) = combine (st81-code hi) (st9-code lo)

-- ★★ 拆分与拼接互逆
split-join729 : ∀ s → split729 (join729 s) ≡ s
split-join729 (hi , lo) =
  trans (cong (λ z → st81-decode (proj₁ z) , st9-decode (proj₂ z))
              (remQuot-combine {n = 81} {k = 9} (st81-code hi) (st9-code lo)))
        (cong₂ (λ a b → (a , b)) (st81-decode-code hi) (st9-decode-code lo))

join-split729 : ∀ k → join729 (split729 k) ≡ k
join-split729 k =
  trans (cong₂ (λ a b → combine a b) (st81-code-decode (proj₁ q)) (st9-code-decode (proj₂ q)))
        (combine-remQuot {n = 81} 9 k)
  where
  q = remQuot {81} 9 k

------------------------------------------------------------------------
-- §5 Fin 数字与 Trit 数字之间的换算
------------------------------------------------------------------------

st9→low2 : State9 → Low2
st9→low2 (x , y) = fin3ToTrit x ∷ fin3ToTrit y ∷ []

low2→st9 : Low2 → State9
low2→st9 (x ∷ y ∷ []) = tritToFin3 x , tritToFin3 y

st81→high4 : State81 → High4
st81→high4 (a , (b , c , d)) = fin3ToTrit a ∷ fin3ToTrit b ∷ fin3ToTrit c ∷ fin3ToTrit d ∷ []

high4→st81 : High4 → State81
high4→st81 (a ∷ b ∷ c ∷ d ∷ []) = tritToFin3 a , (tritToFin3 b , tritToFin3 c , tritToFin3 d)

low2→st9-st9→low2 : ∀ s → low2→st9 (st9→low2 s) ≡ s
low2→st9-st9→low2 (x , y) = cong₂ (λ a b → (a , b)) (f3-to-tr-to-f3 x) (f3-to-tr-to-f3 y)

st9→low2-low2→st9 : ∀ v → st9→low2 (low2→st9 v) ≡ v
st9→low2-low2→st9 (x ∷ y ∷ []) = cong₂ (λ a b → a ∷ b ∷ []) (tr-to-f3-to-tr x) (tr-to-f3-to-tr y)

high4→st81-st81→high4 : ∀ s → high4→st81 (st81→high4 s) ≡ s
high4→st81-st81→high4 (a , (b , c , d)) =
  cong₂ (λ p q → (p , q)) (f3-to-tr-to-f3 a)
    (cong₂ (λ x y → (x , y)) (f3-to-tr-to-f3 b)
      (cong₂ (λ x y → (x , y)) (f3-to-tr-to-f3 c) (f3-to-tr-to-f3 d)))

st81→high4-high4→st81 : ∀ v → st81→high4 (high4→st81 v) ≡ v
st81→high4-high4→st81 (a ∷ b ∷ c ∷ d ∷ []) =
  cong₂ (λ p q → p ++ q)
    (cong₂ (λ x y → x ∷ y ∷ []) (tr-to-f3-to-tr a) (tr-to-f3-to-tr b))
    (cong₂ (λ x y → x ∷ y ∷ []) (tr-to-f3-to-tr c) (tr-to-f3-to-tr d))

------------------------------------------------------------------------
-- §6 进位链
------------------------------------------------------------------------

carry→ℕ : Bool → ℕ
carry→ℕ false = zero
carry→ℕ true = suc zero

-- ★ 一位加 1：结果是 (进位 , 新数字)；2 加 1 归零并进位
incT : Trit → Bool × Trit
incT T₀ = false , T₁
incT T₁ = false , T₂
incT T₂ = true , T₀

incT-lin : ∀ x → tritToℕ (proj₂ (incT x)) + 3 * carry→ℕ (proj₁ (incT x)) ≡ suc (tritToℕ x)
incT-lin T₀ = refl
incT-lin T₁ = refl
incT-lin T₂ = refl

-- 进位链：给最后一位加 1，逐位往上传；返回 (进位输出 , 新数字串)。空串的进位输入直接输出。
ripple : ∀ n → Vec Trit n → Bool × Vec Trit n
ripple zero [] = true , []
ripple (suc n) (x ∷ xs) = step x (ripple n xs)
  where
  step : Trit → Bool × Vec Trit n → Bool × Vec Trit (suc n)
  step x (false , xs′) = false , (x ∷ xs′)
  step x (true , xs′) = put (incT x) xs′
    where
    put : Bool × Trit → Vec Trit n → Bool × Vec Trit (suc n)
    put (c , x′) xs′ = c , (x′ ∷ xs′)

-- 低 2 trit 加 1：满 9 归零并输出进位
inc9 : State9 → Bool × State9
inc9 s = (proj₁ r , low2→st9 (proj₂ r))
  where
  r = ripple 2 (st9→low2 s)

-- 高 4 trit 加 1：满 81 归零并输出进位
inc81 : State81 → Bool × State81
inc81 s = (proj₁ r , high4→st81 (proj₂ r))
  where
  r = ripple 4 (st81→high4 s)

-- 4+2 拆分上的一步：先加低 2 trit；满 9 归零并向高 4 trit 进位；最高位的进位丢掉（模 729 回绕）
inc-split : State81 × State9 → State81 × State9
inc-split (hi , lo) = step hi (inc9 lo)
  where
  step : State81 → Bool × State9 → State81 × State9
  step hi (false , lo′) = hi , lo′
  step hi (true , lo′) = proj₂ (inc81 hi) , lo′

-- ★ 729 上的增量：进位链给出的那个
inc729 : Fin 729 → Fin 729
inc729 k = join729 (inc-split (split729 k))

-- 数字串上的写法：6 位数字串上行波进位，最高位的进位丢掉（模 729 回绕）。
-- 它与 inc729 是同一个增量的两种写法（Tryte729Table.incTryte-inc729）。
incTryte : Tryte₆ → Tryte₆
incTryte t = proj₂ (ripple 6 t)
