p = '/tmp/hk2/probe-rank3/m44/gen_m44.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (a[:70], s.count(a))
    s = s.replace(a, b)


rep("""# 一项: (cf ⊗ ct) ⊗ ((dv ⊗ bk) ⊗ (du ⊗ kk)) = ((cf ⊗ ct) ⊗ (dv ⊗ du)) ⊗ (bk ⊗ kk)
TERM = SOLVE('cf ct dv bk du kk',
             R(R('cf', 'ct'), R(R('dv', 'bk'), R('du', 'kk'))),
             R(R(R('cf', 'ct'), R('dv', 'du')), R('bk', 'kk')),
             '(coef p) (c (t p)) (δc a (v p)) (δc b k) (δc k\\' (u p)) (δc k k)')
# 一块: (cf ⊗ ct) ⊗ (dv ⊗ du) = bk ⊗ ((cf ⊗ ct) ⊗ (du ⊗ dv))
CORE = SOLVE('cf ct dv du bk',
             R(R('cf', 'ct'), R('dv', 'du')),
             R('bk', R(R('cf', 'ct'), R('du', 'dv'))),
             '(coef p) (c (t p)) (δc a (v p)) (δc k\\' (u p)) (δc b k)')
""", """# 一项（块 p、列 j）: (cf ⊗ ct) ⊗ ((dv ⊗ bj) ⊗ (du ⊗ kj)) = ((cf ⊗ ct) ⊗ (dv ⊗ du)) ⊗ (bj ⊗ kj)
TERM = SOLVE('cf ct dv bj du kj',
             R(R('cf', 'ct'), R(R('dv', 'bj'), R('du', 'kj'))),
             R(R(R('cf', 'ct'), R('dv', 'du')), R('bj', 'kj')),
             "(coef p) (c (t p)) (δc a (v p)) (δc b j) (δc k' (u p)) (δc k j)")
# 块的核心与 H 的求和项只差 δc a (v p)、δc k′ (u p) 的次序
CORE = SOLVE('cf ct dv du',
             R(R('cf', 'ct'), R('dv', 'du')),
             R(R('cf', 'ct'), R('du', 'dv')),
             "(coef p) (c (t p)) (δc a (v p)) (δc k' (u p))")
""")
rep("""  read-c : ∀ p k k' k → (fc (combine p k) (k' , k)) ≡ ((δc k' (u p)) ⊗ (δc k k))
  read-c p k k' k = cong (λ q → (δc k' (u (proj₁ q))) ⊗ (δc k (proj₂ q))) (remQuot-combine p k)
""", """  read-c : ∀ p j k' k → (fc (combine p j) (k' , k)) ≡ ((δc k' (u p)) ⊗ (δc k j))
  read-c p j k' k = cong (λ q → (δc k' (u (proj₁ q))) ⊗ (δc k (proj₂ q))) (remQuot-combine p j)
""")
rep("""  -- 一列之内只有 k = b 那一项活着: Σ_k C ⊗ ([b = k] ⊗ [k = k]) = C
  inner : ∀ (C : Trit) (b : Fin 3) → sumFin (λ k → C ⊗ ((δc b k) ⊗ (δc k k))) ≡ C
  inner C b =
    trans (sumFin-scale C (λ k → (δc b k) ⊗ (δc k k)))
          (trans (cong (λ q → C ⊗ q) (trans (sumFin-δ (λ k → δc k k) b) (δc-self b))) (⊗-identityʳ C))

  -- 一个块: P 项里属于块 p 的那一行, 加起来等于 core
  block : ∀ c a b k' k p →
    sumFin (λ k → (fa (combine p k) c) ⊗ ((fb (combine p k) (a , b)) ⊗ (fc (combine p k) (k' , k)))) ≡ (core c a b k' p)
  block c a b k' k p =
    trans (sumFin-cong (λ k → trans (cong (λ q → q ⊗ ((fb (combine p k) (a , b)) ⊗ (fc (combine p k) (k' , k))))) (read-a p k c))
                       (trans (cong (λ q → ((coef p) ⊗ (c (t p))) ⊗ (q ⊗ (fc (combine p k) (k' , k))))) (read-b p k a b))
                              (cong (λ q → ((coef p) ⊗ (c (t p))) ⊗ (((δc a (v p)) ⊗ (δc b k)) ⊗ q)) (read-c p k k' k)))))
          (trans (sumFin-cong (λ k → @TERM@)) (inner (core c a b k' p) b))
""", """  -- 一个块之内、列 j 上: [b = j] 与 [k = j] 同时成立只有 j = b = k, 所以 Σ_j C ⊗ ([b = j] ⊗ [k = j]) = C ⊗ [b = k]
  inner : ∀ (C : Trit) (b k : Fin 3) → sumFin (λ j → C ⊗ ((δc b j) ⊗ (δc k j))) ≡ (C ⊗ (δc b k))
  inner C b k =
    trans (sumFin-scale C (λ j → (δc b j) ⊗ (δc k j)))
          (cong (λ q → C ⊗ q) (trans (sumFin-δ (λ j → δc k j) b) (δc-sym k b)))

  -- 一个块: 属于块 p 的那一行加起来, 等于 core ⊗ [b = k]
  block : ∀ c a b k' k p →
    sumFin (λ j → (fa (combine p j) c) ⊗ ((fb (combine p j) (a , b)) ⊗ (fc (combine p j) (k' , k)))) ≡ ((core c a b k' p) ⊗ (δc b k))
  block c a b k' k p =
    trans (sumFin-cong (λ j → trans (cong (λ q → q ⊗ ((fb (combine p j) (a , b)) ⊗ (fc (combine p j) (k' , k))))) (read-a p j c))
                       (trans (cong (λ q → ((coef p) ⊗ (c (t p))) ⊗ (q ⊗ (fc (combine p j) (k' , k))))) (read-b p j a b))
                              (cong (λ q → ((coef p) ⊗ (c (t p))) ⊗ (((δc a (v p)) ⊗ (δc b j)) ⊗ q)) (read-c p j k' k)))))
          (trans (sumFin-cong (λ j → @TERM@)) (inner (core c a b k' p) b k))
""")
rep("""            (trans (sumFin-cong (block c a b k' k))
                   (trans (sumFin-cong (λ p → @CORE@))
                          (trans (sumFin-scale (δc b k) (λ p → ((coef p) ⊗ (c (t p))) ⊗ ((δc k' (u p)) ⊗ (δc a (v p)))))
                                 (trans (cong (λ q → (δc b k) ⊗ q) (H c k' a)) (sym (SL-eval (par B c) a b k' k)))))))
""", """            (trans (sumFin-cong (block c a b k' k))
                   (trans (sumFin-⊗ʳ (λ p → (core c a b k' p)) (δc b k))
                          (trans (cong (λ q → q ⊗ (δc b k)) (sumFin-cong (λ p → @CORE@)))
                                 (trans (cong (λ q → q ⊗ (δc b k)) (H c k' a))
                                        (sym (SL-eval (par B c) a b k' k)))))))
""")
rep("open import Sovereign.Base.Trit using (Trit; T₁; T₂; _⊕_; _⊗_; ⊗-identityʳ)\n",
    "open import Sovereign.Base.Trit using (Trit; T₁; T₂; _⊕_; _⊗_)\n")
rep("open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ; δc-self)\n",
    "open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)\n"
    "open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (δc-sym)\n")
rep("open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-combine)\n",
    "open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-combine; sumFin-⊗ʳ)\n")
rep("sumFin-combine(TensorRankPowGF3) / SL-eval(M36)", "sumFin-combine·sumFin-⊗ʳ(TensorRankPowGF3) / SL-eval(M36)")
rep("δc·sumFin-δ·δc-self(GF3Dim) /", "δc·sumFin-δ(GF3Dim) / δc-sym(TensorRankFlattenGF3) /")
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok', len(s.encode()))
