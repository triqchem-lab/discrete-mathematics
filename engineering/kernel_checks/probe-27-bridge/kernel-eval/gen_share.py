# -*- coding: utf-8 -*-
"""微基准生成器（生成到本目录）：内核归约时 let 绑定 / 函数实参 / 重复子项是否共享求值。
   isPrimeB N 是一个单位开销；D 算一次，A/B/C/E 各引用四次，只是写法不同。
       python3 -I engineering/kernel_checks/probe-27-bridge/kernel-eval/gen_share.py N
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

N = int(sys.argv[1])
exp = "true" if all(N % d for d in range(2, N)) else "false"
P = "isPrimeB %d" % N

HEAD = """{-# OPTIONS --rewriting --guardedness #-}
-- 微基准：内核归约时 let 绑定 / 函数实参 / 重复子项是否共享求值。isPrimeB @N@ 是单位开销。
module @MOD@ where

open import Data.Nat using (ℕ; zero; suc; _∸_; _%_)
open import Data.Bool using (Bool; true; false; _∧_; not)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.List using (all; []; _∷_)

isZero : ℕ → Bool
isZero zero = true
isZero (suc n) = false

-- 燃料 k：依次试除 2 … k+1（故意写得低效：O(n) 次除法，每次 O(n)）
noDiv : ℕ → ℕ → Bool
noDiv zero n = true
noDiv (suc d) n = (not (isZero (n % suc (suc d)))) ∧ noDiv d n

isPrimeB : ℕ → Bool
isPrimeB n = noDiv (n ∸ 2) n

"""
TAIL = {
    "Z": "probe : true ≡ true\nprobe = refl\n",
    "D": "probe : @P@ ≡ @EXP@\nprobe = refl\n",
    "A": "probe : (let p = @P@ in p ∧ p ∧ p ∧ p) ≡ @EXP@\nprobe = refl\n",
    "B": "probe : (@P@ ∧ @P@ ∧ @P@ ∧ @P@) ≡ @EXP@\nprobe = refl\n",
    "C": "probe : (λ (p : Bool) → p ∧ p ∧ p ∧ p) (@P@) ≡ @EXP@\nprobe = refl\n",
    "E": "probe : all (λ _ → @P@) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) ≡ @EXP@\nprobe = refl\n",
}
for k, t in TAIL.items():
    src = (HEAD + t).replace("@N@", str(N)).replace("@MOD@", "SHARE" + k).replace("@P@", P).replace("@EXP@", exp)
    open(os.path.join(HERE, "SHARE%s.agda" % k), "w", encoding="utf-8").write(src)
print("written; N = %d; expected = %s" % (N, exp))
