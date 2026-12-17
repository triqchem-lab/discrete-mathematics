{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.TernaryTrie4
-- 深度 4 的三叉前缀树（3 → 9 → 27 → 81）：结点与叶子、三叉寻址、路径编码、前缀分解与前缀分离，
-- 以及与 State27（前三层）、Fin 81（叶子）的桥。
--
-- 数学背景：路径 = Trit 串（Trit 取 Base.Trit，标准三进制 {0,1,2}，不取平衡三进制），从根起第一位是最高位。
--   深度 k 的结点就是长度 k 的路径 TriePath k = Vec Trit k，深度 4 的结点是叶子。
--   「3 → 9 → 27 → 81」说的是各层的结点数 = 3^k：第 k 层的路径与 Fin (3^k) 一一对应（code 与 Tryte729Split 的往返），
--   等长路径的码两两不同（path-code-injective）。寻址是按位选支：trie-step 一位、trie-walk 一路（trie-walk-full）。
--
-- 什么由 Trie 值承担、什么不由（先说清楚，免得把话说多）：
--   · Trie n 每个深度只有满树这一种取值（trie-unique），所以叶子不能靠「到达的 Trie 值」区分——
--     叶子的身份只能由路径给出。前缀的唯一 / 分离因此是对路径的编码证的（path-code-injective、prefix-separate），
--     不是对 Trie 值证的；寻址（trie-walk）在满树里对任何路径都走得通（trie-walk-full）。
--   · 内容在编码的分解律上：
--       ★★ lin-split          任意切点 k + n：码(前缀 ++ 后缀) = 码(前缀)·3^n + 码(后缀)（对前缀长度归纳）
--       ★★ code-split-*       闭深度上的 Fin 版（1+1、2+1、3+1、1+3、3+3、4+2）
--       ★★ prefix-lower/upper 前缀 p 下面的叶子码落在 [码(p)·3^m, (码(p)+1)·3^m) 里（高位是地址、低位是偏移）
--       ★  prefix-cover       这一段里的每个数都是 p 下面某个叶子的码
--       ★★ prefix-separate    两条路径若有公共的叶子，前缀就相同
--   · 与 State27 / State81 的桥：★★ code₃-st27（前三层的路径码 = State27 的编码）、★★ level₄（第 4 层）、
--       ★★ st81-code-trie、★ bracketings-agree（「(前三层, 家)」与「(方, (州, 部, 家))」两种括号读法是同一个 Fin 81）。
--
-- 与 Logic.Tryte729Split / Tryte729Table 的关系：Tryte729Table 的 split-trite（4+2）与 pair27-trite（3+3）是对 729 个
--   Tryte 逐个归约的枚举证明；这里的 code-split-4+2 / code-split-3+3 是同两条规律对任意长度归纳的证明（lin-split 的
--   闭深度推论），但说法取在 p ++ r 这种拼接形状上——不替代那两张枚举表。
-- 本模块只做编码与寻址的结构，不带任何语义。0 postulate / 0 洞 / 0 REWRITE 规则。
module Sovereign.Logic.TernaryTrie4 where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
  using (^-distribˡ-+-*; *-comm; *-identityˡ; +-identityʳ; +-comm; m≤m+n; +-mono-≤-<; +-monoʳ-<; *-monoʳ-≤)
open import Data.Nat.Solver
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.Fin using (Fin; combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (toℕ-injective; toℕ-combine)
open import Data.Vec using (Vec; []; _∷_; _++_; head; tail)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToℕ; tritToFin3)
open import Sovereign.Algebra.FieldTower.GF27 using (GF27)
open import Sovereign.Logic.State27
  using (State27; lin27; st27-code; st27-lin27-toℕ;
         st27-toGF; gfTo-st27; st27-toGF-gfTo; gfTo-st27-toGF)
open import Sovereign.Logic.Tryte729Split
  using (vec→fin; fin→vec; lin; fin→vec-vec→fin; vec→fin-fin→vec; toℕ-vec→fin;
         State81; lin81; st81-code; toℕ-st81-code; high4→st81)

------------------------------------------------------------------------
-- §1 三叉树与寻址
------------------------------------------------------------------------

-- 深度为 n 的三叉树：深度 0 只有叶子；深度 suc n 是三棵深度 n 的子树，按 T₀ / T₁ / T₂ 排
data Trie : ℕ → Set where
  trie-leaf : Trie zero
  trie-node : ∀ {n} → Trie n → Trie n → Trie n → Trie (suc n)

-- 满树：每个结点三支俱全
fullTrie : ∀ n → Trie n
fullTrie zero = trie-leaf
fullTrie (suc n) = trie-node (fullTrie n) (fullTrie n) (fullTrie n)

-- 深度 4 的满树
trie4 : Trie 4
trie4 = fullTrie 4

-- 三叉寻址：一位地址选一棵子树
trie-step : ∀ {n} → Trit → Trie (suc n) → Trie n
trie-step T₀ (trie-node a _ _) = a
trie-step T₁ (trie-node _ b _) = b
trie-step T₂ (trie-node _ _ c) = c

-- 沿路径从根往下走 k 步（路径的第一位最先用）
trie-walk : ∀ k n → Vec Trit k → Trie (k + n) → Trie n
trie-walk zero n [] t = t
trie-walk (suc k) n (x ∷ p) t = trie-walk k n p (trie-step x t)

-- ★ 满树里任何路径都走得通，走到的一定是满的子树
trie-walk-full : ∀ k n (p : Vec Trit k) → trie-walk k n p (fullTrie (k + n)) ≡ fullTrie n
trie-walk-full zero n [] = refl
trie-walk-full (suc k) n (T₀ ∷ p) = trie-walk-full k n p
trie-walk-full (suc k) n (T₁ ∷ p) = trie-walk-full k n p
trie-walk-full (suc k) n (T₂ ∷ p) = trie-walk-full k n p

-- 深度 4 的满树里，任何 4 位地址都走到叶子
trie4-leaf : (p : Vec Trit 4) → trie-walk 4 zero p trie4 ≡ trie-leaf
trie4-leaf p = trie-walk-full 4 zero p

-- ★ Trie n 的取值只有满树一种：trie-node 要求三棵子树同深，构造出来的只能是满树。
--   所以寻址的内容在路径与编码上（§2 起），不在 Trie 值上。
trie-unique : ∀ n (t : Trie n) → t ≡ fullTrie n
trie-unique zero trie-leaf = refl
trie-unique (suc n) (trie-node a b c) =
  trans (cong (λ z → trie-node z b c) (trie-unique n a))
    (trans (cong (λ z → trie-node (fullTrie n) z c) (trie-unique n b))
           (cong (λ z → trie-node (fullTrie n) (fullTrie n) z) (trie-unique n c)))

------------------------------------------------------------------------
-- §2 路径与编码
------------------------------------------------------------------------

-- 深度 k 的结点 = 从根到它的路径；深度 4 的结点是叶子
TriePath : ℕ → Set
TriePath k = Vec Trit k

-- 第 k 层结点的地址编码：第 k 层 ↔ Fin (3^k)（往返是 Tryte729Split 的 vec→fin / fin→vec）
code : ∀ k → TriePath k → Fin (3 ^ k)
code k = vec→fin k

code₁ : TriePath 1 → Fin 3
code₁ = code 1

code₂ : TriePath 2 → Fin 9
code₂ = code 2

code₃ : TriePath 3 → Fin 27
code₃ = code 3

code₄ : TriePath 4 → Fin 81
code₄ = code 4

-- 叶子 ↔ Fin 81
leaf-of : Fin 81 → TriePath 4
leaf-of = fin→vec 4

leaf-of-code₄ : ∀ p → leaf-of (code₄ p) ≡ p
leaf-of-code₄ = fin→vec-vec→fin 4

code₄-leaf-of : ∀ k → code₄ (leaf-of k) ≡ k
code₄-leaf-of = vec→fin-fin→vec 4

-- ★★ 前缀唯一性：等长的两条路径码相同，就只能是同一条
path-code-injective : ∀ k (p q : TriePath k) → code k p ≡ code k q → p ≡ q
path-code-injective k p q e =
  trans (sym (fin→vec-vec→fin k p)) (trans (cong (fin→vec k) e) (fin→vec-vec→fin k q))

------------------------------------------------------------------------
-- §3 前缀分解律
------------------------------------------------------------------------

-- ★★ 任意切点：码(前缀 ++ 后缀) = 码(前缀)·3^n + 码(后缀)。对前缀长度归纳
lin-split : ∀ k n (p : Vec Trit k) (r : Vec Trit n) →
            lin (k + n) (p ++ r) ≡ lin k p * 3 ^ n + lin n r
lin-split zero n [] r = refl
lin-split (suc k) n (x ∷ p) r =
  trans (cong (λ z → 3 ^ (k + n) * tritToℕ x + z) (lin-split k n p r))
    (trans (cong (λ z → z * tritToℕ x + (lin k p * 3 ^ n + lin n r)) (^-distribˡ-+-* 3 k n))
           (solve 5 (λ a b c d e → (a :* b) :* c :+ (d :* b :+ e) := (a :* c :+ d) :* b :+ e)
                  refl (3 ^ k) (3 ^ n) (tritToℕ x) (lin k p) (lin n r)))

-- ★ Fin 码按读数合成
code-compose-ℕ : ∀ k n (p : Vec Trit k) (r : Vec Trit n) →
                 toℕ (vec→fin (k + n) (p ++ r)) ≡ toℕ (vec→fin k p) * 3 ^ n + toℕ (vec→fin n r)
code-compose-ℕ k n p r =
  trans (toℕ-vec→fin (k + n) (p ++ r))
    (trans (lin-split k n p r)
           (cong₂ (λ a b → a * 3 ^ n + b) (sym (toℕ-vec→fin k p)) (sym (toℕ-vec→fin n r))))

-- 读数等于「第二个分量的个数 × 第一个 + 第二个」的 Fin 值，就是 combine
≡-combine : ∀ {m n} (i : Fin m) (j : Fin n) (x : Fin (m * n)) →
            toℕ x ≡ toℕ i * n + toℕ j → x ≡ combine i j
≡-combine {m} {n} i j x e =            -- 签名里的隐式名在子句体里不可引用，要在子句上绑
  toℕ-injective
    (trans e (trans (cong (λ z → z + toℕ j) (*-comm (toℕ i) n)) (sym (toℕ-combine i j))))

-- 末尾再乘一个 1 不改变读数。fzero 的下标必须显式写成 zero：签名里 toℕ 接受任意下标，
-- 没有别的约束去定它，留着隐式就成了未解元变量（并把下游的隐式一起拖住）。
combine-fzero : ∀ (d : Trit) → toℕ (combine (tritToFin3 d) (fzero {zero})) ≡ toℕ (tritToFin3 d)
combine-fzero d =
  trans (toℕ-combine (tritToFin3 d) (fzero {zero}))
    (trans (+-identityʳ (1 * toℕ (tritToFin3 d))) (*-identityˡ (toℕ (tritToFin3 d))))

-- 一位的路径码就是那位数字的 Fin 3
vec→fin-suc : ∀ (d : Trit) → vec→fin 1 (d ∷ []) ≡ tritToFin3 d
vec→fin-suc d = toℕ-injective (combine-fzero d)

-- ★★ 闭深度上的 Fin 版。一般切点的两边下标不同（3^k * 3^n 与 3^(k+n) 只命题相等），要搬运；
--    下面这六种的下标都是闭数，两边按定义同型，不需要搬运。
code-split-1+1 : ∀ (x d : Trit) →
                 vec→fin 2 ((x ∷ []) ++ (d ∷ [])) ≡ combine (vec→fin 1 (x ∷ [])) (tritToFin3 d)
code-split-2+1 : ∀ (p : Vec Trit 2) (d : Trit) →
                 vec→fin 3 (p ++ (d ∷ [])) ≡ combine (vec→fin 2 p) (tritToFin3 d)
code-split-3+1 : ∀ (p : Vec Trit 3) (d : Trit) →
                 vec→fin 4 (p ++ (d ∷ [])) ≡ combine (vec→fin 3 p) (tritToFin3 d)
code-split-1+3 : ∀ (x : Trit) (r : Vec Trit 3) →
                 vec→fin 4 ((x ∷ []) ++ r) ≡ combine (tritToFin3 x) (vec→fin 3 r)
code-split-3+3 : ∀ (p r : Vec Trit 3) → vec→fin 6 (p ++ r) ≡ combine (vec→fin 3 p) (vec→fin 3 r)
code-split-4+2 : ∀ (p : Vec Trit 4) (r : Vec Trit 2) → vec→fin 6 (p ++ r) ≡ combine (vec→fin 4 p) (vec→fin 2 r)

code-split-1+1 x d =
  trans (≡-combine (vec→fin 1 (x ∷ [])) (vec→fin 1 (d ∷ []))
                   (vec→fin 2 ((x ∷ []) ++ (d ∷ [])))
                   (code-compose-ℕ 1 1 (x ∷ []) (d ∷ [])))
        (cong (λ z → combine (vec→fin 1 (x ∷ [])) z) (vec→fin-suc d))
code-split-2+1 p d =
  trans (≡-combine (vec→fin 2 p) (vec→fin 1 (d ∷ []))
                   (vec→fin 3 (p ++ (d ∷ [])))
                   (code-compose-ℕ 2 1 p (d ∷ [])))
        (cong (λ z → combine (vec→fin 2 p) z) (vec→fin-suc d))
code-split-3+1 p d =
  trans (≡-combine (vec→fin 3 p) (vec→fin 1 (d ∷ []))
                   (vec→fin 4 (p ++ (d ∷ [])))
                   (code-compose-ℕ 3 1 p (d ∷ [])))
        (cong (λ z → combine (vec→fin 3 p) z) (vec→fin-suc d))
code-split-1+3 x r =
  trans (≡-combine (vec→fin 1 (x ∷ [])) (vec→fin 3 r)
                   (vec→fin 4 ((x ∷ []) ++ r))
                   (code-compose-ℕ 1 3 (x ∷ []) r))
        (cong (λ z → combine z (vec→fin 3 r)) (vec→fin-suc x))
code-split-3+3 p r =
  ≡-combine (vec→fin 3 p) (vec→fin 3 r) (vec→fin 6 (p ++ r)) (code-compose-ℕ 3 3 p r)
code-split-4+2 p r =
  ≡-combine (vec→fin 4 p) (vec→fin 2 r) (vec→fin 6 (p ++ r)) (code-compose-ℕ 4 2 p r)

------------------------------------------------------------------------
-- §4 前缀下面是哪一段叶子
------------------------------------------------------------------------

trit≤2 : ∀ x → tritToℕ x ≤ 2
trit≤2 T₀ = z≤n
trit≤2 T₁ = s≤s z≤n
trit≤2 T₂ = s≤s (s≤s z≤n)

-- ★ 任何路径的码小于 3^(长度)
lin-bound : ∀ n (v : Vec Trit n) → lin n v < 3 ^ n
lin-bound zero [] = s≤s z≤n
lin-bound (suc n) (x ∷ v) =
  subst (λ z → 3 ^ n * tritToℕ x + lin n v < z) eq
        (+-mono-≤-< (*-monoʳ-≤ (3 ^ n) (trit≤2 x)) (lin-bound n v))
  where
  -- 常数写成 con，原子只有 3 ^ n（把字面量当原子传进去，求解器的法向形会卡住）
  eq : 3 ^ n * 2 + 3 ^ n ≡ 3 * 3 ^ n
  eq = solve 1 (λ a → a :* con 2 :+ a := con 3 :* a) refl (3 ^ n)

-- ★★ 前缀 p（长度 k）下面的叶子，码不小于 码(p)·3^m
prefix-lower : ∀ k m (p : Vec Trit k) (r : Vec Trit m) →
               lin k p * 3 ^ m ≤ lin (k + m) (p ++ r)
prefix-lower k m p r =
  subst (λ z → lin k p * 3 ^ m ≤ z) (sym (lin-split k m p r))
        (m≤m+n (lin k p * 3 ^ m) (lin m r))

-- ★★ 并且小于 (码(p)+1)·3^m
prefix-upper : ∀ k m (p : Vec Trit k) (r : Vec Trit m) →
               lin (k + m) (p ++ r) < suc (lin k p) * 3 ^ m
prefix-upper k m p r =
  subst (λ z → lin (k + m) (p ++ r) < z) (+-comm (lin k p * 3 ^ m) (3 ^ m))
    (subst (λ z → z < lin k p * 3 ^ m + 3 ^ m) (sym (lin-split k m p r))
           (+-monoʳ-< (lin k p * 3 ^ m) (lin-bound m r)))

-- ★ 段里的每个数都是 p 下面某个叶子的码（后缀取 fin→vec m j）
prefix-cover : ∀ k m (p : Vec Trit k) (j : Fin (3 ^ m)) →
               lin (k + m) (p ++ (fin→vec m j)) ≡ lin k p * 3 ^ m + toℕ j
prefix-cover k m p j =
  trans (lin-split k m p (fin→vec m j))
    (trans (cong (λ z → lin k p * 3 ^ m + z) (sym (toℕ-vec→fin m (fin→vec m j))))
           (cong (λ z → lin k p * 3 ^ m + z) (cong toℕ (vec→fin-fin→vec m j))))

-- ★★ 前缀分离：两条路径若是同一个叶子的，前 k 位就相同
prefix-separate : ∀ k m (p q : Vec Trit k) (r s : Vec Trit m) → p ++ r ≡ q ++ s → p ≡ q
prefix-separate zero m [] [] r s e = refl
prefix-separate (suc k) m (x ∷ p) (y ∷ q) r s e =
  cong₂ (λ a as → a ∷ as) (cong head e) (prefix-separate k m p q r s (cong tail e))

-- 逆否说法：前缀不同，底下就没有公共叶子
prefix-separate′ : ∀ k m (p q : Vec Trit k) (r s : Vec Trit m) →
                   p ≢ q → p ++ r ≢ q ++ s
prefix-separate′ k m p q r s ne e = ne (prefix-separate k m p q r s e)

------------------------------------------------------------------------
-- §5 与 State27（前三层）、Fin 81（第 4 层）的桥
------------------------------------------------------------------------

-- 前三层的路径 ↔ GF27（Trit × Trit × Trit）；再往下是 State27 现成的互转
pathToGF : TriePath 3 → GF27
pathToGF (x ∷ y ∷ z ∷ []) = x , y , z

gfToPath : GF27 → TriePath 3
gfToPath (x , y , z) = x ∷ y ∷ z ∷ []

pathToGF-gfToPath : ∀ g → pathToGF (gfToPath g) ≡ g
pathToGF-gfToPath (x , y , z) = refl

gfToPath-pathToGF : ∀ p → gfToPath (pathToGF p) ≡ p
gfToPath-pathToGF (x ∷ y ∷ z ∷ []) = refl

toState27 : TriePath 3 → State27
toState27 p = gfTo-st27 (pathToGF p)

toPath3 : State27 → TriePath 3
toPath3 s = gfToPath (st27-toGF s)

toState27-toPath3 : ∀ s → toState27 (toPath3 s) ≡ s
toState27-toPath3 s =
  trans (cong gfTo-st27 (sym (pathToGF-gfToPath (st27-toGF s)))) (gfTo-st27-toGF s)

toPath3-toState27 : ∀ p → toPath3 (toState27 p) ≡ p
toPath3-toState27 p =
  trans (cong gfToPath (st27-toGF-gfTo (pathToGF p))) (gfToPath-pathToGF p)

-- ★★ 前三层的路径码就是 State27 的编码（只差末尾多乘的一个 fzero）
code₃-st27 : ∀ p → st27-code (toState27 p) ≡ code₃ p
code₃-st27 (x ∷ y ∷ z ∷ []) =
  cong (λ w → combine (tritToFin3 x) w)
    (cong (λ w → combine (tritToFin3 y) w) (sym (vec→fin-suc z)))

-- 读数口径一致
lin3-lin27 : ∀ p → lin 3 p ≡ lin27 (toState27 p)
lin3-lin27 p =
  sym (trans (st27-lin27-toℕ (toState27 p))
       (trans (cong toℕ (code₃-st27 p)) (toℕ-vec→fin 3 p)))

-- ★★ 第 4 层：前三层的 State27 编码 × 3 + 家 = 叶子的 Fin 81 编码
level₄ : ∀ (p : TriePath 3) (d : Trit) →
         vec→fin 4 (p ++ (d ∷ [])) ≡ combine (st27-code (toState27 p)) (tritToFin3 d)
level₄ p d =
  trans (code-split-3+1 p d) (cong (λ z → combine z (tritToFin3 d)) (sym (code₃-st27 p)))

-- ★★ 另一种括号读法：State81 = 方 × (州, 部, 家) 的编码，也是叶子的 Fin 81 编码
st81-code-trie : ∀ q → st81-code (high4→st81 q) ≡ code₄ q
st81-code-trie (a ∷ b ∷ c ∷ d ∷ []) =
  trans (cong (λ z → combine (tritToFin3 a) z) (code₃-st27 (b ∷ c ∷ d ∷ [])))
        (sym (code-split-1+3 a (b ∷ c ∷ d ∷ [])))

-- 读数口径一致
lin4-lin81 : ∀ q → lin81 (high4→st81 q) ≡ lin 4 q
lin4-lin81 q =
  trans (sym (toℕ-st81-code (high4→st81 q)))
        (trans (cong toℕ (st81-code-trie q)) (toℕ-vec→fin 4 q))

front3 : Vec Trit 4 → TriePath 3
front3 (a ∷ b ∷ c ∷ _ ∷ []) = a ∷ b ∷ c ∷ []

last4 : Vec Trit 4 → Trit
last4 (_ ∷ _ ∷ _ ∷ d ∷ []) = d

-- ★ 两种括号读法给出同一个 Fin 81：(前三层的 State27 编码, 家) = (方, (州, 部, 家))
bracketings-agree : ∀ q → combine (st27-code (toState27 (front3 q))) (tritToFin3 (last4 q)) ≡
                          st81-code (high4→st81 q)
bracketings-agree (a ∷ b ∷ c ∷ d ∷ []) =
  trans (sym (level₄ (a ∷ b ∷ c ∷ []) d)) (sym (st81-code-trie (a ∷ b ∷ c ∷ d ∷ [])))
