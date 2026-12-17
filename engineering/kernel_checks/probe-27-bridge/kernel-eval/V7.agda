{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- 标定探针 V7（不进库）：选代表元的递归每步用 with 定型比较结果，累加器只是参数表里的字面三元组。
-- 运行：agda --no-write-interfaces -i src -i engineering/kernel_checks/probe-27-bridge/kernel-eval \
--       engineering/kernel_checks/probe-27-bridge/kernel-eval/V7.agda   （2026-12-16：240 个样本约 10 秒）
module V7 where

open import Data.Nat using (ℕ; _+_; _*_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List using (List; []; _∷_; map; foldr; all; any; concatMap; allFin; filterᵇ; _++_; replicate; concat)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (all?)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; tritToFin3)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (_≟ₜ_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3 using (N₃; N²₃)
open import Sovereign.Logic.OrbitCount27 using (noEig)

Trip : Set
Trip = Trit × Trit × Trit

allTrit : List Trit
allTrit = T₀ ∷ T₁ ∷ T₂ ∷ []

allTrip : List Trip
allTrip =
  concatMap (λ x → concatMap (λ y → map (λ z → x , y , z) allTrit) allTrit) allTrit

allPos : List (Fin 3 × Fin 3)
allPos = concatMap (λ i → map (λ j → i , j) (allFin 3)) (allFin 3)

teq : Trit → Trit → Bool
teq a b = isYes (a ≟ₜ b)

matEqB : Mat₃ → Mat₃ → Bool
matEqB A B = all (λ p → teq (A (proj₁ p) (proj₂ p)) (B (proj₁ p) (proj₂ p))) allPos

par : Mat₃ → Mat₃ → Trip → Mat₃
par N N2 (x , y , z) i j = (x ⊗ I₃ i j) ⊕ ((y ⊗ N i j) ⊕ (z ⊗ N2 i j))

noEigM : Mat₃ → Bool
noEigM N =
  noEig (N fzero fzero) (N fzero (fsuc fzero)) (N fzero (fsuc (fsuc fzero)))
        (N (fsuc fzero) fzero) (N (fsuc fzero) (fsuc fzero)) (N (fsuc fzero) (fsuc (fsuc fzero)))
        (N (fsuc (fsuc fzero)) fzero) (N (fsuc (fsuc fzero)) (fsuc fzero))
        (N (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 按位的字典序比较
infix 4 _t<ᵇ_
_t<ᵇ_ : Trit → Trit → Bool
a t<ᵇ b = (toℕ (tritToFin3 a)) <ᵇ (toℕ (tritToFin3 b))

lexLt : List (Trit × Trit) → Bool
lexLt [] = false
lexLt ((a , b) ∷ l) = if a t<ᵇ b then true else if teq a b then lexLt l else false

ltB : Mat₃ → Mat₃ → Bool
ltB M M′ = lexLt (map (λ p → M (proj₁ p) (proj₂ p) , M′ (proj₁ p) (proj₂ p)) allPos)

isScalar : Trip → Bool
isScalar (x , T₀ , T₀) = true
isScalar (x , T₀ , T₁) = false
isScalar (x , T₀ , T₂) = false
isScalar (x , T₁ , z) = false
isScalar (x , T₂ , z) = false

atMost1 : {A : Set} → List A → Bool
atMost1 [] = true
atMost1 (x ∷ []) = true
atMost1 (x ∷ y ∷ l) = false

-- 成员搜索：按 9 个位置逐位筛参数，剩下的候选再做整矩阵比较
inS? : Mat₃ → Mat₃ → Mat₃ → Bool
inS? N N2 M =
  any (λ s → matEqB (par N N2 s) M)
      (foldr (λ p cands →
                filterᵇ (λ s → teq (par N N2 s (proj₁ p) (proj₂ p)) (M (proj₁ p) (proj₂ p))) cands)
             allTrip allPos)

-- 分桶：用一串取值把列表逐层分开，每桶至多一个
sepDistinct : {A : Set} → List (A → Trit) → List A → Bool
sepDistinct [] l = atMost1 l
sepDistinct (k ∷ ks) l =
  if atMost1 l then true else
  all (λ v → sepDistinct ks (filterᵇ (λ s → teq (k s) v) l)) allTrit

-- 24 个非纯量参数
nsTrip : List Trip
nsTrip = filterᵇ (λ s → not (isScalar s)) allTrip

-- 代表元的参数：非纯量成员中按位字典序最小的那个（初值取 N² 自己的参数）
-- 结构递归：每一步先用 with 把「候选 s 是否小于当前最小 acc」一次定型；
-- 累加器始终是参数表里的字面三元组（不是没求值的表达式），所以不会被反复重算。
pickFrom : Mat₃ → Mat₃ → Trip → List Trip → Trip
pickFrom N N2 acc [] = acc
pickFrom N N2 acc (s ∷ l) with ltB (par N N2 s) (par N N2 acc)
... | true  = pickFrom N N2 s l
... | false = pickFrom N N2 acc l

pick : Mat₃ → Mat₃ → Trip
pick N N2 = pickFrom N N2 (T₀ , T₀ , T₁) nsTrip

-- N 自己就是代表元？
repIs : Mat₃ → Mat₃ → Bool
repIs N N2 with pick N N2
... | (x , y , z) = matEqB (par N N2 (x , y , z)) N

-- 非纯量成员全部无特征值
nonscalarNoEig : Mat₃ → Mat₃ → Bool
nonscalarNoEig N N2 = all (λ s → noEigM (par N N2 s)) nsTrip

-- 27 个成员两两不同
distinctS : Mat₃ → Mat₃ → Bool
distinctS N N2 = sepDistinct (map (λ p s → par N N2 s (proj₁ p) (proj₂ p)) allPos) allTrip

-- 逐生成元事实：非纯量成员无特征值 ∧ 成员两两不同 ∧ N、N² ∈ S(代表元) ∧ 代表元² ∈ S(N)
okGen : Mat₃ → Mat₃ → Bool
okGen N N2 with pick N N2
... | (x , y , z) =
  let R  = par N N2 (x , y , z)
      R2 = mm₃ R R
  in nonscalarNoEig N N2 ∧ distinctS N N2 ∧
     inS? R R2 N ∧ inS? R R2 N2 ∧ inS? N N2 R2

sampleN : List Mat₃
sampleN = map (par N₃ N²₃) nsTrip

big : List Mat₃
big = concat (replicate 10 sampleN)

-- M40 手写的 N²₃ 与库里的乘法一致
chk-N² : isYes (all? λ i → all? λ j → mm₃ N₃ N₃ i j ≟ₜ N²₃ i j) ≡ true
chk-N² = refl

probe-v7 : all (λ N → okGen N (mm₃ N N)) big ≡ true
probe-v7 = refl
