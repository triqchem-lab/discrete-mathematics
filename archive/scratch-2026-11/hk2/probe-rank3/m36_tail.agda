--------------------------------------------------------------------------------
-- §3 超平面投影: prj ν = a₀(i₀ j₀)·ν − ⟨a₀, ν⟩·E(i₀ j₀)   （整体差一个非零标量, 不用除法）
--------------------------------------------------------------------------------

-- 把 Mat₃ 读成位置上的函数
at₃ : Mat₃ → Pos 3 → Trit
at₃ A (p , q) = A p q

-- 双重和的三条线性律（Flatten 的 sumX-swap 的邻居）
sumX-cong : ∀ {n} {F G : Pos n → Trit} → (∀ x → (F x) ≡ (G x)) → sumX F ≡ sumX G
sumX-cong h = sumFin-cong (λ p → sumFin-cong (λ q → h (p , q)))

sumX-add : ∀ {n} (F G : Pos n → Trit) → sumX (λ x → ((F x) ⊕ (G x))) ≡ ((sumX F) ⊕ (sumX G))
sumX-add F G =
  trans (sumFin-cong (λ p → sumFin-add (λ q → F (p , q)) (λ q → G (p , q))))
        (sumFin-add (λ p → sumFin (λ q → F (p , q))) (λ p → sumFin (λ q → G (p , q))))

sumX-scale₃ : ∀ {n} (k : Trit) (u c : Pos n → Trit) →
  sumX (λ x → (k ⊗ ((u x) ⊗ (c x)))) ≡ (k ⊗ sumX (λ x → ((u x) ⊗ (c x))))
sumX-scale₃ k u c =
  trans (sumFin-cong (λ p → sumFin-scale₃ k (λ q → u (p , q)) (λ q → c (p , q))))
        (sumFin-scale k (λ p → sumFin (λ q → ((u (p , q)) ⊗ (c (p , q)))))))

-- Σ_x −(s·(u x·e x)) ≡ (−s)·Σ_x u x·e x
sumX-neg : ∀ (s : Trit) (u e : Pos 3 → Trit) →
  sumX (λ x → negate (s ⊗ ((u x) ⊗ (e x)))) ≡ ((negate s) ⊗ sumX (λ x → ((u x) ⊗ (e x))))
sumX-neg s u e =
  trans (sumX-cong (λ x → TritSolver.solve 3 (λ a b c → :- (a :* (b :* c)) := (:- a) :* (b :* c)) refl s (u x) (e x)))
        (sumX-scale₃ (negate s) u e)

-- −y·x ≡ −(x·y)
neg-⊗-comm : ∀ (x y : Trit) → (negate y) ⊗ x ≡ negate (x ⊗ y)
neg-⊗-comm x y = TritSolver.solve 2 (λ a b → (:- b) :* a := :- (a :* b)) refl x y

-- 内积 ⟨A, B⟩ = Σ_{pq} A_{pq}·B_{pq}
dot₃ : Mat₃ → Mat₃ → Trit
dot₃ A B = sumX (λ x → ((at₃ A x) ⊗ (at₃ B x)))

dot₃-T₂ : ∀ (a₀ A B : Mat₃) →
  sumX (λ x → ((at₃ a₀ x) ⊗ ((at₃ A x) ⊕ (T₂ ⊗ (at₃ B x))))) ≡ ((dot₃ a₀ A) ⊕ (T₂ ⊗ (dot₃ a₀ B)))
dot₃-T₂ a₀ A B =
  trans (sumX-cong (λ x → TritSolver.solve 4 (λ p r t s → p :* (r :+ (t :* s)) := (p :* r) :+ (t :* (p :* s)))
                                       refl (at₃ a₀ x) (at₃ A x) T₂ (at₃ B x)))
        (trans (sumX-add (λ x → ((at₃ a₀ x) ⊗ (at₃ A x))) (λ x → (T₂ ⊗ ((at₃ a₀ x) ⊗ (at₃ B x)))))
              (cong (λ v → (dot₃ a₀ A) ⊕ v) (sumX-scale₃ T₂ (at₃ a₀) (at₃ B))))

dot₃-mix : ∀ (a₀ A B : Mat₃) →
  (dot₃ a₀ (λ p q → ((A p q) ⊕ (T₂ ⊗ (B p q))))) ≡
  sumX (λ x → ((at₃ a₀ x) ⊗ ((at₃ A x) ⊕ (T₂ ⊗ (at₃ B x)))))
dot₃-mix a₀ A B = sumX-cong (λ { (p , q) → refl })

dot₃-T₂′ : ∀ (a₀ A B : Mat₃) →
  (dot₃ a₀ (λ p q → ((A p q) ⊕ (T₂ ⊗ (B p q))))) ≡ ((dot₃ a₀ A) ⊕ (T₂ ⊗ (dot₃ a₀ B)))
dot₃-T₂′ a₀ A B = trans (dot₃-mix a₀ A B) (dot₃-T₂ a₀ A B)

-- 沿 E(i₀ j₀) 方向把 ν 投到 ker a₀ 上
prj : Mat₃ → Fin 3 → Fin 3 → Mat₃ → Mat₃
prj a₀ i₀ j₀ ν i j = ((a₀ i₀ j₀) ⊗ (ν i j)) ⊕ negate ((dot₃ a₀ ν) ⊗ ((δc i₀ i) ⊗ (δc j₀ j)))

-- 位置上的读法（x 是变元时 at₃ 不归约, 所以单列）
at₃-prj : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) (x : Pos 3) →
  (at₃ (prj a₀ i₀ j₀ ν) x) ≡
  ((a₀ i₀ j₀) ⊗ (at₃ ν x)) ⊕ negate ((dot₃ a₀ ν) ⊗ ((δc i₀ (proj₁ x)) ⊗ (δc j₀ (proj₂ x))))
at₃-prj a₀ i₀ j₀ ν (p , q) = refl

-- 基矩阵: 只在 (i, j) 处为 1
basis-mat : Fin 3 → Fin 3 → Mat₃
basis-mat i j p q = (δc i p) ⊗ (δc j q)

at₃-basis : ∀ (i j : Fin 3) (x : Pos 3) → (at₃ (basis-mat i j) x) ≡ ((δc i (proj₁ x)) ⊗ (δc j (proj₂ x)))
at₃-basis i j (p , q) = refl

-- ⟨A, E(i₀ j₀)⟩ = A(i₀ j₀): 三步（换序 → 对列求和 → 对行求和）
bp₁ : ∀ (A : Mat₃) (i₀ j₀ : Fin 3) →
  sumX (λ x → ((at₃ A x) ⊗ ((δc i₀ (proj₁ x)) ⊗ (δc j₀ (proj₂ x))))) ≡
  sumX (λ x → ((δc j₀ (proj₂ x)) ⊗ ((at₃ A x) ⊗ (δc i₀ (proj₁ x)))))
bp₁ A i₀ j₀ = sumX-cong (λ x → TritSolver.solve 3 (λ a r s → a :* (r :* s) := s :* (a :* r))
                                       refl (at₃ A x) (δc i₀ (proj₁ x)) (δc j₀ (proj₂ x)))

bp₂ : ∀ (A : Mat₃) (i₀ j₀ : Fin 3) →
  sumX (λ x → ((δc j₀ (proj₂ x)) ⊗ ((at₃ A x) ⊗ (δc i₀ (proj₁ x))))) ≡
  sumFin (λ p → ((A p j₀) ⊗ (δc i₀ p)))
bp₂ A i₀ j₀ = sumFin-cong (λ p → sumFin-δ (λ q → ((A p q) ⊗ (δc i₀ p))) j₀)

bp₃ : ∀ (A : Mat₃) (i₀ j₀ : Fin 3) → sumFin (λ p → ((A p j₀) ⊗ (δc i₀ p))) ≡ (A i₀ j₀)
bp₃ A i₀ j₀ =
  trans (sumFin-cong (λ p → TritSolver.solve 2 (λ a r → a :* r := r :* a) refl (A p j₀) (δc i₀ p)))
        (sumFin-δ (λ p → A p j₀) i₀)

basis-pick : ∀ (A : Mat₃) (i₀ j₀ : Fin 3) →
  sumX (λ x → ((at₃ A x) ⊗ ((δc i₀ (proj₁ x)) ⊗ (δc j₀ (proj₂ x))))) ≡ (A i₀ j₀)
basis-pick A i₀ j₀ = trans (bp₁ A i₀ j₀) (trans (bp₂ A i₀ j₀) (bp₃ A i₀ j₀))

-- ⟨A, E(i₀ j₀)⟩ = A(i₀ j₀)
dot₃-basis : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) → (dot₃ a₀ (basis-mat i₀ j₀)) ≡ (a₀ i₀ j₀)
dot₃-basis a₀ i₀ j₀ =
  trans (sumX-cong (λ x → cong (λ v → (at₃ a₀ x) ⊗ v) (at₃-basis i₀ j₀ x))) (basis-pick a₀ i₀ j₀)

dot₃-prj : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) →
  (dot₃ a₀ (prj a₀ i₀ j₀ ν)) ≡
  sumX (λ x → ((at₃ a₀ x) ⊗ (((a₀ i₀ j₀) ⊗ (at₃ ν x)) ⊕
                             negate ((dot₃ a₀ ν) ⊗ ((δc i₀ (proj₁ x)) ⊗ (δc j₀ (proj₂ x)))))))
dot₃-prj a₀ i₀ j₀ ν = sumX-cong (λ x → cong (λ v → (at₃ a₀ x) ⊗ v) (at₃-prj a₀ i₀ j₀ ν x))

-- ★ 投影落在核里: ⟨a₀, prj ν⟩ = a₀(i₀ j₀)·⟨a₀,ν⟩ − ⟨a₀,ν⟩·a₀(i₀ j₀) = 0
prj-kernel : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) → (dot₃ a₀ (prj a₀ i₀ j₀ ν)) ≡ T₀
prj-kernel a₀ i₀ j₀ ν = trans (dot₃-prj a₀ i₀ j₀ ν) (trans k₁ k₂)
  where
  d₃ : Pos 3 → Trit
  d₃ x = (δc i₀ (proj₁ x)) ⊗ (δc j₀ (proj₂ x))
  F : Pos 3 → Trit
  F x = (a₀ i₀ j₀) ⊗ ((at₃ a₀ x) ⊗ (at₃ ν x))
  G : Pos 3 → Trit
  G x = negate ((dot₃ a₀ ν) ⊗ ((at₃ a₀ x) ⊗ (d₃ x)))
  -- 逐项重排 → 可加性拆成两块 → 第一块提出 a₀(i₀ j₀), 第二块提出 −⟨a₀,ν⟩ 并用基矩阵的内积
  k₁ : sumX (λ x → ((at₃ a₀ x) ⊗ (((a₀ i₀ j₀) ⊗ (at₃ ν x)) ⊕ negate ((dot₃ a₀ ν) ⊗ (d₃ x))))) ≡
       ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)) ⊕ ((negate (dot₃ a₀ ν)) ⊗ (a₀ i₀ j₀))
  k₁ =
    trans (sumX-cong (λ x → TritSolver.solve 5 (λ p q r s e → p :* ((q :* r) :+ :- (s :* e)) := (q :* (p :* r)) :+ :- (s :* (p :* e)))
                                       refl (at₃ a₀ x) (a₀ i₀ j₀) (at₃ ν x) (dot₃ a₀ ν) (d₃ x)))
          (trans (sumX-add F G)
                (trans (cong (λ v → v ⊕ (sumX G)) (sumX-scale₃ (a₀ i₀ j₀) (at₃ a₀) (at₃ ν)))
                      (trans (cong (λ v → ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)) ⊕ v) (sumX-neg (dot₃ a₀ ν) (at₃ a₀) d₃))
                            (cong (λ v → ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)) ⊕ ((negate (dot₃ a₀ ν)) ⊗ v)) (basis-pick a₀ i₀ j₀))))))
  k₂ : ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)) ⊕ ((negate (dot₃ a₀ ν)) ⊗ (a₀ i₀ j₀)) ≡ T₀
  k₂ = trans (cong (λ v → ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)) ⊕ v) (neg-⊗-comm (a₀ i₀ j₀) (dot₃ a₀ ν)))
             (⊕-inverse ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)))

-- a·x ≡ 0, a ≠ 0 ⟹ x ≡ 0
⊗-zero-cancel : ∀ (a x : Trit) → a ≢ T₀ → (a ⊗ x) ≡ T₀ → x ≡ T₀
⊗-zero-cancel a x piv h =
  trans (sym (p-scale-cancel a x piv)) (trans (cong (λ v → (inv3 a) ⊗ v) h) (⊗-zeroʳ (inv3 a)))

-- 主元处的读法: prj ν (i₀ j₀) ≡ a₀(i₀ j₀)·ν(i₀ j₀) − ⟨a₀, ν⟩
prj-piv : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) →
  (prj a₀ i₀ j₀ ν i₀ j₀) ≡ (((a₀ i₀ j₀) ⊗ (ν i₀ j₀)) ⊕ negate (dot₃ a₀ ν))
prj-piv a₀ i₀ j₀ ν =
  trans (cong (λ v → ((a₀ i₀ j₀) ⊗ (ν i₀ j₀)) ⊕ negate ((dot₃ a₀ ν) ⊗ v)) δδ-one)
        (cong (λ v → ((a₀ i₀ j₀) ⊗ (ν i₀ j₀)) ⊕ negate v) (⊗-identityʳ (dot₃ a₀ ν)))
  where
  δδ-one : ((δc i₀ i₀) ⊗ (δc j₀ j₀)) ≡ T₁
  δδ-one = trans (cong (λ v → (δc i₀ i₀) ⊗ v) (δc-self j₀)) (trans (cong (λ v → v ⊗ T₁) (δc-self i₀)) refl)

-- ★ 主元复原: prj ν ≡ 0 且 ν 的主元为 0 ⟹ ν ≡ 0（核恰好是直线 span{E(i₀ j₀)}）
prj-inj : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) → ((a₀ i₀ j₀) ≢ T₀) →
  (∀ p q → (prj a₀ i₀ j₀ ν p q) ≡ T₀) → ((ν i₀ j₀) ≡ T₀) → ∀ p q → (ν p q) ≡ T₀
prj-inj a₀ i₀ j₀ ν piv h hv p q = ⊗-zero-cancel (a₀ i₀ j₀) (ν p q) piv (nonpiv p q)
  where
  -- 主元处: a₀(i₀ j₀)·ν(i₀ j₀) − ⟨a₀,ν⟩ = 0, 而 ν(i₀ j₀) = 0 ⟹ ⟨a₀,ν⟩ = 0
  d-zero : (dot₃ a₀ ν) ≡ T₀
  d-zero = neg-zero→zero (dot₃ a₀ ν) (sym zero-eq)
    where
    zero-eq : T₀ ≡ negate (dot₃ a₀ ν)
    zero-eq =
      trans (sym (trans (prj-piv a₀ i₀ j₀ ν) (h i₀ j₀)))
            (trans (cong (λ v → v ⊕ negate (dot₃ a₀ ν))
                         (trans (cong (λ v → (a₀ i₀ j₀) ⊗ v) hv) (⊗-zeroʳ (a₀ i₀ j₀))))
                  (⊕-identityˡ (negate (dot₃ a₀ ν))))
  -- 其余位置: a₀(i₀ j₀)·ν(p q) − ⟨a₀,ν⟩·δδ = 0 且 ⟨a₀,ν⟩ = 0 ⟹ a₀(i₀ j₀)·ν(p q) = 0
  nonpiv : ((a₀ i₀ j₀) ⊗ (ν p q)) ≡ T₀
  nonpiv =
    trans (sym (⊕-identityʳ ((a₀ i₀ j₀) ⊗ (ν p q))))
          (trans (cong (λ v → ((a₀ i₀ j₀) ⊗ (ν p q)) ⊕ v) zero-δδ) (sym (h p q)))
    where
    zero-δδ : T₀ ≡ negate ((dot₃ a₀ ν) ⊗ ((δc i₀ p) ⊗ (δc j₀ q)))
    zero-δδ =
      trans (sym (cong (λ v → negate v) (⊗-zeroˡ ((δc i₀ p) ⊗ (δc j₀ q)))))
            (cong (λ v → negate (v ⊗ ((δc i₀ p) ⊗ (δc j₀ q)))) (sym d-zero))

-- 线性: prj (A + 2·B) ≡ prj A + 2·prj B
prj-lin : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (A B : Mat₃) (i j : Fin 3) →
  (prj a₀ i₀ j₀ (λ p q → ((A p q) ⊕ (T₂ ⊗ (B p q)))) i j) ≡
  ((prj a₀ i₀ j₀ A i j) ⊕ (T₂ ⊗ (prj a₀ i₀ j₀ B i j)))
prj-lin a₀ i₀ j₀ A B i j =
  trans (cong (λ v → ((a₀ i₀ j₀) ⊗ ((A i j) ⊕ (T₂ ⊗ (B i j)))) ⊕ negate (v ⊗ ((δc i₀ i) ⊗ (δc j₀ j))))
             (dot₃-T₂′ a₀ A B))
        (TritSolver.solve 7 (λ x y u v w d t → (x :* (y :+ (t :* u))) :+ :- ((v :+ (t :* w)) :* d)
                                                := ((x :* y) :+ :- (v :* d)) :+ (t :* ((x :* u) :+ :- (w :* d))))
                          refl (a₀ i₀ j₀) (A i j) (B i j) (dot₃ a₀ A) (dot₃ a₀ B) ((δc i₀ i) ⊗ (δc j₀ j)) T₂)

-- 0 ↦ 1 ↦ 2 ↦ 0（与自身永不相等）
rot₃ : Fin 3 → Fin 3
rot₃ fzero = fsuc fzero
rot₃ (fsuc fzero) = fsuc (fsuc fzero)
rot₃ (fsuc (fsuc fzero)) = fzero

rot₃≢ : ∀ i → i ≢ (rot₃ i)
rot₃≢ fzero ()
rot₃≢ (fsuc fzero) ()
rot₃≢ (fsuc (fsuc fzero)) ()

-- 非零见证: prj 把 E(rot i₀, j₀) 送到在 (rot i₀, j₀) 处取值 a₀(i₀ j₀) 的矩阵, 不是零
prj-ne : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) → (prj a₀ i₀ j₀ (basis-mat (rot₃ i₀) j₀) (rot₃ i₀) j₀) ≡ (a₀ i₀ j₀)
prj-ne a₀ i₀ j₀ =
  trans (cong (λ v → ((a₀ i₀ j₀) ⊗ v) ⊕ negate ((dot₃ a₀ (basis-mat (rot₃ i₀) j₀)) ⊗ ((δc i₀ (rot₃ i₀)) ⊗ (δc j₀ j₀))))
             δδ-one)
  (trans (cong (λ v → ((a₀ i₀ j₀) ⊗ T₁) ⊕ negate (v ⊗ ((δc i₀ (rot₃ i₀)) ⊗ (δc j₀ j₀))))
               (dot₃-basis a₀ (rot₃ i₀) j₀))
        (trans (cong (λ v → ((a₀ i₀ j₀) ⊗ T₁) ⊕ negate ((a₀ (rot₃ i₀) j₀) ⊗ v)) δδ-zero)
              (trans (cong (λ v → v ⊕ negate ((a₀ (rot₃ i₀) j₀) ⊗ T₀)) (⊗-identityʳ (a₀ i₀ j₀)))
                    (trans (cong (λ v → (a₀ i₀ j₀) ⊕ v) (⊗-zeroʳ (a₀ (rot₃ i₀) j₀)))
                          (⊕-identityʳ (a₀ i₀ j₀))))))
  where
  δδ-one : ((δc (rot₃ i₀) (rot₃ i₀)) ⊗ (δc j₀ j₀)) ≡ T₁
  δδ-one = trans (cong (λ v → (δc (rot₃ i₀) (rot₃ i₀)) ⊗ v) (δc-self j₀))
                 (trans (cong (λ v → v ⊗ T₁) (δc-self (rot₃ i₀))) refl)
  δδ-zero : ((δc i₀ (rot₃ i₀)) ⊗ (δc j₀ j₀)) ≡ T₀
  δδ-zero = trans (cong (λ v → v ⊗ (δc j₀ j₀)) (δc-neq i₀ (rot₃ i₀) (rot₃≢ i₀))) (⊗-zeroˡ (δc j₀ j₀))

prj-ne≢ : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) → ((a₀ i₀ j₀) ≢ T₀) → ((prj a₀ i₀ j₀ (basis-mat (rot₃ i₀) j₀) (rot₃ i₀) j₀) ≢ T₀)
prj-ne≢ a₀ i₀ j₀ piv e = piv (trans (sym (prj-ne a₀ i₀ j₀)) e)

--------------------------------------------------------------------------------
-- §4 ★ 缩合限制: 首因子向量空间上的线性映射不增加项数
--------------------------------------------------------------------------------

-- 核心等式: Σ_i (Σ_x s x ⊗ a i x) ⊗ (b i y ⊗ c i z) ≡ Σ_x s x ⊗ T x y z
--   （M22 restrict-eq 的位置对版本: 和换成双重和, 证明同构）
slice-eq : ∀ {n r} {Y Z : Set} (T : Pos n → Y → Z → Trit) (ρ : RankLE (Pos n) Y Z T r) (s : Pos n → Trit) (y : Y) (z : Z) →
  sumFin (λ i → (sumX (λ x → ((s x) ⊗ (ra ρ i x)))) ⊗ ((rb ρ i y) ⊗ (rc ρ i z))) ≡
  sumX (λ x → ((s x) ⊗ (T x y z)))
slice-eq {n} {r} {Y} {Z} T ρ s y z =
  trans (sumFin-cong stepA) (trans stepB1 (trans stepB2 (trans stepB3 (sumX-cong stepC))))
  where
  bc : Fin r → Trit
  bc i = (rb ρ i y) ⊗ (rc ρ i z)
  g : Pos n → Fin r → Trit
  g x i = (bc i) ⊗ ((s x) ⊗ (ra ρ i x))
  -- 每个项: 对调两个因子, 再把 bc 分配进对 x 的求和
  stepA : ∀ i → (sumX (λ x → ((s x) ⊗ (ra ρ i x)))) ⊗ (bc i) ≡ sumX (λ x → (g x i))
  stepA i = trans (⊗-comm (sumX (λ x → ((s x) ⊗ (ra ρ i x)))) (bc i)) (sym (sumX-scale₃ (bc i) s (ra ρ i)))
  -- 两个和交换的三步: 补单位元 T₁ → sumX-swap → 去掉单位元
  stepB1 : sumFin (λ i → sumX (λ x → (g x i))) ≡ sumFin (λ i → ((sumX (λ x → (g x i))) ⊗ T₁))
  stepB1 = sumFin-cong (λ i → sym (⊗-identityʳ (sumX (λ x → (g x i)))))
  stepB2 : sumFin (λ i → ((sumX (λ x → (g x i))) ⊗ T₁)) ≡ sumX (λ x → sumFin (λ i → ((g x i) ⊗ T₁)))
  stepB2 = sumX-swap g (λ _ → T₁)
  stepB3 : sumX (λ x → sumFin (λ i → ((g x i) ⊗ T₁))) ≡ sumX (λ x → sumFin (λ i → (g x i)))
  stepB3 = sumX-cong (λ x → sumFin-cong (λ i → ⊗-identityʳ (g x i)))
  -- 每个 x: 重排, 提公因子 s x, 再用原分解
  stepC1 : ∀ x i → ((bc i) ⊗ ((s x) ⊗ (ra ρ i x))) ≡ ((s x) ⊗ ((ra ρ i x) ⊗ (bc i)))
  stepC1 x i = trans (⊗-comm (bc i) ((s x) ⊗ (ra ρ i x))) (⊗-assoc (s x) (ra ρ i x) (bc i))
  stepC : ∀ x → sumFin (λ i → (g x i)) ≡ ((s x) ⊗ (T x y z))
  stepC x = trans (sumFin-cong (λ i → stepC1 x i))
                 (trans (sumFin-scale₃ (s x) (λ i → ra ρ i x) bc) (cong (λ v → (s x) ⊗ v) (rank-eq ρ x y z)))

-- ★ 缩合限制: 首因子与一族向量 s j 缩合后的张量 Σ_x s j x ⊗ T x y z 仍有 r 项分解
rank-slice : (X' : Set) → ∀ {n r} {Y Z : Set} (T : Pos n → Y → Z → Trit) (s : X' → Pos n → Trit) →
  RankLE (Pos n) Y Z T r → RankLE X' Y Z (λ j y z → sumX (λ x → ((s j x) ⊗ (T x y z)))) r
rank-slice X' T s ρ = record
  { ra = λ i j → sumX (λ x → ((s j x) ⊗ (ra ρ i x)))
  ; rb = rb ρ
  ; rc = rc ρ
  ; rank-eq = λ j y z → slice-eq T ρ (s j) y z
  }

-- 限制到超平面的张量: 首因子投影到 ker a₀ 之后的切片
HT : Mat₃ → Fin 3 → Fin 3 → Mat₃ → Pos 3 → Out 3 → Trit
HT a₀ i₀ j₀ ν y z = SL (prj a₀ i₀ j₀ ν) y z

-- 切片就是位置上的双重和
SL-sumX : ∀ (A : Mat₃) (y : Pos 3) (z : Out 3) → sumX (λ x → ((at₃ A x) ⊗ (mm 3 x y z))) ≡ (SL A y z)
SL-sumX A y z = refl

-- ★ ⟨3,3,3⟩ 的 r 项分解限制到超平面仍是 r 项（首因子 = 投影后的 ν 与原首因子的内积）
hyp-decomp : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) (a₀ : Mat₃) (i₀ j₀ : Fin 3) →
  RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) r
hyp-decomp ρ a₀ i₀ j₀ =
  rank-cong (λ ν y z → SL-sumX (prj a₀ i₀ j₀ ν) y z) (rank-slice Mat₃ (mm 3) (λ ν → at₃ (prj a₀ i₀ j₀ ν)) ρ)

--------------------------------------------------------------------------------
-- §5 ★★ 限制到超平面的张量至少 10 项
--------------------------------------------------------------------------------

-- x + 2x ≡ 0
⊕T₂ : ∀ x → (x ⊕ (T₂ ⊗ x)) ≡ T₀
⊕T₂ T₀ = refl
⊕T₂ T₁ = refl
⊕T₂ T₂ = refl

-- −x ≡ 2·x
neg≡T₂⊗ : ∀ x → (negate x) ≡ (T₂ ⊗ x)
neg≡T₂⊗ T₀ = refl
neg≡T₂⊗ T₁ = refl
neg≡T₂⊗ T₂ = refl

SL-cong : ∀ (A B : Mat₃) (y : Pos 3) (z : Out 3) → (∀ i j → (A i j) ≡ (B i j)) → (SL A y z) ≡ (SL B y z)
SL-cong A B y z h = sumFin-cong (λ i → sumFin-cong (λ j → cong (λ v → v ⊗ (mm 3 (i , j) y z)) (h i j)))

-- 0 项分解: HT ≡ 0, 切片是两个秩一项之和（权全为零）⟹ 投影恒零
hyp-zero : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) zero) (ν : Mat₃) →
  ∀ i j → (prj a₀ i₀ j₀ ν i j) ≡ T₀
hyp-zero a₀ i₀ j₀ ρ ν = SL-not-2 (prj a₀ i₀ j₀ ν) w₀ p₀ q₀ h
  where
  w₀ : Fin 2 → Trit
  w₀ = λ _ → T₀
  p₀ : Fin 2 → Pos 3 → Trit
  p₀ = λ _ _ → T₁
  q₀ : Fin 2 → Out 3 → Trit
  q₀ = λ _ _ → T₁
  h : ∀ y z → (SL (prj a₀ i₀ j₀ ν) y z) ≡ sumFin (λ u → ((w₀ u) ⊗ ((p₀ u y) ⊗ (q₀ u z))))
  h y z = sym (rank-eq ρ ν y z)

-- 1 项分解: HT 是一个秩一项, 当然是两个秩一项之和 ⟹ 投影恒零
hyp-one : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) (suc zero)) (ν : Mat₃) →
  ∀ i j → (prj a₀ i₀ j₀ ν i j) ≡ T₀
hyp-one a₀ i₀ j₀ ρ ν = SL-not-2 (prj a₀ i₀ j₀ ν) w₁ p₁ q₁ h
  where
  w₁ : Fin 2 → Trit
  w₁ fzero = ra ρ fzero ν
  w₁ (fsuc u) = T₀
  p₁ : Fin 2 → Pos 3 → Trit
  p₁ fzero = rb ρ fzero
  p₁ (fsuc u) = λ _ → T₁
  q₁ : Fin 2 → Out 3 → Trit
  q₁ fzero = rc ρ fzero
  q₁ (fsuc u) = λ _ → T₁
  h : ∀ y z → (SL (prj a₀ i₀ j₀ ν) y z) ≡ sumFin (λ u → ((w₁ u) ⊗ ((p₁ u y) ⊗ (q₁ u z))))
  h y z = trans (sym (rank-eq ρ ν y z)) refl

-- Φ: 主元坐标 + 前 j 项的系数（k = j + 2 项分解里, 丢掉最后两项）
Φ : ∀ {j} (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) (suc (suc j))) (ν : Mat₃) →
  Fin (suc j) → Trit
Φ a₀ i₀ j₀ ρ ν fzero = ν i₀ j₀
Φ a₀ i₀ j₀ ρ ν (fsuc i) = ra ρ (i ↑ˡ 2) ν

-- ★ Φ 单射: 坐标相同的两个 ν, 差分只剩最后两项（★ SL-not-2）, 投影后的差为零; 主元坐标再把它复原
Φ-inj : ∀ {j} (a₀ : Mat₃) (i₀ j₀ : Fin 3) → ((a₀ i₀ j₀) ≢ T₀) →
  (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) (suc (suc j))) (ν ν' : Mat₃) →
  (∀ i → (Φ a₀ i₀ j₀ ρ ν i) ≡ (Φ a₀ i₀ j₀ ρ ν' i)) → ∀ x → (at₃ ν x) ≡ (at₃ ν' x)
Φ-inj {j} a₀ i₀ j₀ piv ρ ν ν' hyp (p , q) = sym (⊖-zero→≡ (ν' p q) (ν p q) diff)
  where
  h₀ : (ν i₀ j₀) ≡ (ν' i₀ j₀)
  h₀ = hyp fzero
  hi : ∀ i → (ra ρ (i ↑ˡ 2) ν) ≡ (ra ρ (i ↑ˡ 2) ν')
  hi i = hyp (fsuc i)
  -- 差分矩阵 ν' − ν
  ν₀ : Mat₃
  ν₀ i j' = (ν' i j') ⊕ (T₂ ⊗ (ν i j'))
  -- HT = 前 j 项 ⊕ 最后两项
  S : Mat₃ → Pos 3 → Out 3 → Trit
  S u y z = sumFin (λ i → (ra ρ (i ↑ˡ 2) u) ⊗ ((rb ρ (i ↑ˡ 2) y) ⊗ (rc ρ (i ↑ˡ 2) z)))
  D : Mat₃ → Pos 3 → Out 3 → Trit
  D u y z = sumFin (λ t → (ra ρ (j ↑ʳ t) u) ⊗ ((rb ρ (j ↑ʳ t) y) ⊗ (rc ρ (j ↑ʳ t) z)))
  split : ∀ u y z → (HT a₀ i₀ j₀ u y z) ≡ ((S u y z) ⊕ (D u y z))
  split u y z = trans (sym (rank-eq ρ u y z)) (sumFin-↑ j 2 (λ t → (ra ρ t u) ⊗ ((rb ρ t y) ⊗ (rc ρ t z))))
  -- 两项的权: a ⊕ 2·a′
  ww : Fin 2 → Trit
  ww fzero = (ra ρ (j ↑ʳ fzero) ν) ⊕ (T₂ ⊗ (ra ρ (j ↑ʳ fzero) ν'))
  ww (fsuc fzero) = (ra ρ (j ↑ʳ (fsuc fzero)) ν) ⊕ (T₂ ⊗ (ra ρ (j ↑ʳ (fsuc fzero)) ν'))
  pp : Fin 2 → Pos 3 → Trit
  pp fzero = rb ρ (j ↑ʳ fzero)
  pp (fsuc fzero) = rb ρ (j ↑ʳ (fsuc fzero))
  qq : Fin 2 → Out 3 → Trit
  qq fzero = rc ρ (j ↑ʳ fzero)
  qq (fsuc fzero) = rc ρ (j ↑ʳ (fsuc fzero))
  -- (a) 前 j 项的差分为零
  S≡ : ∀ y z → (S ν y z) ≡ (S ν' y z)
  S≡ y z = sumFin-cong (λ i → cong (λ c → c ⊗ ((rb ρ (i ↑ˡ 2) y) ⊗ (rc ρ (i ↑ˡ 2) z))) (hi i))
  Sa : ∀ y z → ((S ν y z) ⊕ (T₂ ⊗ (S ν' y z))) ≡ T₀
  Sa y z = trans (cong (λ v → (S ν y z) ⊕ (T₂ ⊗ v)) (S≡ y z)) (⊕T₂ (S ν y z))
  -- (b) 最后两项的差分是两个秩一项之和
  Db₀ : ∀ (t : Fin 2) y z →
    ((ra ρ (j ↑ʳ t) ν) ⊗ ((rb ρ (j ↑ʳ t) y) ⊗ (rc ρ (j ↑ʳ t) z))) ⊕
    (T₂ ⊗ ((ra ρ (j ↑ʳ t) ν') ⊗ ((rb ρ (j ↑ʳ t) y) ⊗ (rc ρ (j ↑ʳ t) z)))) ≡
    ((ww t) ⊗ ((pp t y) ⊗ (qq t z)))
  Db₀ t y z = sym (⊗-distribʳ-⊕ (ra ρ (j ↑ʳ t) ν) (T₂ ⊗ (ra ρ (j ↑ʳ t) ν')) ((rb ρ (j ↑ʳ t) y) ⊗ (rc ρ (j ↑ʳ t) z)))
  Db : ∀ y z → ((D ν y z) ⊕ (T₂ ⊗ (D ν' y z))) ≡ sumFin (λ u → ((ww u) ⊗ ((pp u y) ⊗ (qq u z))))
  Db y z =
    trans (cong (λ v → v ⊕ (T₂ ⊗ (D ν' y z))) (sum₂ gν))
    (trans (cong (λ v → (g₀ ⊕ g₁) ⊕ (T₂ ⊗ v)) (sum₂ gν'))
    (trans (TritSolver.solve 5 (λ a b c d t → (a :+ b) :+ (t :* (c :+ d)) := (a :+ (t :* c)) :+ (b :+ (t :* d)))
                              refl g₀ g₁ g₀' g₁' T₂)
    (trans (cong (λ v → v ⊕ (g₁ ⊕ (T₂ ⊗ g₁'))) (Db₀ fzero y z))
           (trans (cong (λ v → (g₀ ⊕ (T₂ ⊗ g₀')) ⊕ v) (Db₀ (fsuc fzero) y z)) (sym (sum₂ W))))))
    where
    gν : Fin 2 → Trit
    gν u = (ra ρ (j ↑ʳ u) ν) ⊗ ((rb ρ (j ↑ʳ u) y) ⊗ (rc ρ (j ↑ʳ u) z))
    gν' : Fin 2 → Trit
    gν' u = (ra σ (j ↑ʳ u) ν') ⊗ ((rb ρ (j ↑ʳ u) y) ⊗ (rc ρ (j ↑ʳ u) z))
    W : Fin 2 → Trit
    W u = (ww u) ⊗ ((pp u y) ⊗ (qq u z))
    g₀ g₁ g₀' g₁' : Trit
    g₀ = gν fzero
    g₁ = gν (fsuc fzero)
    g₀' = gν' fzero
    g₁' = gν' (fsuc fzero)
