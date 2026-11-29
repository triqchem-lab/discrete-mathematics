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
           (trans (cong (λ v → (W₀) ⊕ v) (Db₀ (fsuc fzero) y z)) (sym (sum₂ W))))))
    where
    gν : Fin 2 → Trit
    gν u = (ra ρ (j ↑ʳ u) ν) ⊗ ((rb ρ (j ↑ʳ u) y) ⊗ (rc ρ (j ↑ʳ u) z))
    gν' : Fin 2 → Trit
    gν' u = (ra ρ (j ↑ʳ u) ν') ⊗ ((rb ρ (j ↑ʳ u) y) ⊗ (rc ρ (j ↑ʳ u) z))
    W : Fin 2 → Trit
    W u = (ww u) ⊗ ((pp u y) ⊗ (qq u z))
    g₀ g₁ g₀' g₁' W₀ : Trit
    g₀ = gν fzero
    g₁ = gν (fsuc fzero)
    g₀' = gν' fzero
    g₁' = gν' (fsuc fzero)
    W₀ = W fzero
  -- (c) 合起来: HT ν − HT ν' = T₀ ⊕（两个秩一项之和）
  two : ∀ y z → ((HT a₀ i₀ j₀ ν y z) ⊕ (T₂ ⊗ (HT a₀ i₀ j₀ ν' y z))) ≡
                  sumFin (λ u → ((ww u) ⊗ ((pp u y) ⊗ (qq u z))))
  two y z =
    trans (cong (λ v → v ⊕ (T₂ ⊗ (HT a₀ i₀ j₀ ν' y z))) (split ν y z))
    (trans (cong (λ v → ((S ν y z) ⊕ (D ν y z)) ⊕ (T₂ ⊗ v)) (split ν' y z))
    (trans (TritSolver.solve 5 (λ a b c d t → (a :+ b) :+ (t :* (c :+ d)) := (a :+ (t :* c)) :+ (b :+ (t :* d)))
                              refl (S ν y z) (D ν y z) (S ν' y z) (D ν' y z) T₂)
    (trans (cong (λ v → v ⊕ ((D ν y z) ⊕ (T₂ ⊗ (D ν' y z)))) (Sa y z))
           (trans (⊕-identityˡ ((D ν y z) ⊕ (T₂ ⊗ (D ν' y z)))) (Db y z))))))
  -- (d) 左边又是 SL (prj ν₀): 切片对系数向量线性, 投影也线性
  lhs : ∀ y z → ((HT a₀ i₀ j₀ ν y z) ⊕ (T₂ ⊗ (HT a₀ i₀ j₀ ν' y z))) ≡ (SL (prj a₀ i₀ j₀ ν₀) y z)
  lhs y z = trans (sym (SL-diff a₀ i₀ j₀ ν ν' y z)) (SL-cong dν dν₀ (λ i j' → sym (prj-lin a₀ i₀ j₀ ν ν' i j')) y z)
    where
    dν : Mat₃
    dν i j' = (prj a₀ i₀ j₀ ν i j') ⊕ (T₂ ⊗ (prj a₀ i₀ j₀ ν' i j'))
    dν₀ : Mat₃
    dν₀ = prj a₀ i₀ j₀ ν₀
  -- 由 ★ SL-not-2: 投影后的差为零
  h2 : ∀ y z → (SL (prj a₀ i₀ j₀ ν₀) y z) ≡ sumFin (λ u → ((ww u) ⊗ ((pp u y) ⊗ (qq u z))))
  h2 y z = trans (sym (lhs y z)) (two y z)
  zall : ∀ i j' → (prj a₀ i₀ j₀ ν₀ i j') ≡ T₀
  zall = SL-not-2 (prj a₀ i₀ j₀ ν₀) ww pp qq h2
  -- 主元坐标相同 ⟹ 差分的主元为 0
  zpiv : (ν₀ i₀ j₀) ≡ T₀
  zpiv = trans (sym (cong (λ v → (ν i₀ j₀) ⊕ (T₂ ⊗ v)) h₀)) (⊕T₂ (ν i₀ j₀))
  -- ★ prj-inj: 差分本身为零
  zν₀ : ∀ x → (at₃ ν₀ x) ≡ T₀
  zν₀ x = prj-inj a₀ i₀ j₀ ν₀ piv zall zpiv (proj₁ x) (proj₂ x)
  diff : ((ν p q) ⊕ negate (ν' p q)) ≡ T₀
  diff = trans (cong (λ s → (ν p q) ⊕ s) (sym (neg≡T₂⊗ (ν' p q)))) (zν₀ (p , q))

-- 切片对系数向量的差分: SL (A + 2·B) ≡ SL A + 2·SL B（SL-lin 的加式换序）
SL-diff : ∀ (A B : Mat₃) (y : Pos 3) (z : Out 3) →
  (SL (λ i j → ((A i j) ⊕ (T₂ ⊗ (B i j)))) y z) ≡ ((SL A y z) ⊕ (T₂ ⊗ (SL B y z)))
SL-diff A B y z =
  trans (SL-cong (λ i j → ((A i j) ⊕ (T₂ ⊗ (B i j)))) (λ i j → ((T₂ ⊗ (B i j)) ⊕ (A i j))) y z
                 (λ i j → ⊕-comm (A i j) (T₂ ⊗ (B i j))))
        (trans (SL-lin T₂ B A y z) (⊕-comm (T₂ ⊗ (SL B y z)) (SL A y z)))

-- 鸽笼: Φ 单射 ⟹ 3⁹ ≤ 3^{j+1} ⟹ j + 1 ≥ 9
hyp-ge9 : ∀ {j} (a₀ : Mat₃) (i₀ j₀ : Fin 3) → ((a₀ i₀ j₀) ≢ T₀) →
  (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) (suc (suc j))) → 9 ≤ (suc j)
hyp-ge9 {j} a₀ i₀ j₀ piv ρ = ≮⇒≥ contra
  where
  -- 解码: Fin (3⁹) 上的系数 ↦ 矩阵（位置按 combine 编号）
  dec₉ : Fin (3 ^ 9) → Mat₃
  dec₉ κ p q = toFun 9 κ (combine p q)
  φ : Fin (3 ^ 9) → Fin (3 ^ (suc j))
  φ κ = fromFun (suc j) (Φ a₀ i₀ j₀ ρ (dec₉ κ))
  -- 单射: 坐标相同 ⟹（Φ 单射）矩阵逐点相同 ⟹ 编号全同 ⟹ 原下标相同
  φ-injective : Injective _≡_ _≡_ φ
  φ-injective {κ} {κ'} h =
    trans (sym (fromFun-toFun 9 κ))
      (trans (fromFun-cong 9 (toFun 9 κ) (toFun 9 κ') all-eq)
             (fromFun-toFun 9 κ'))
    where
    Φ-eq : ∀ i → (Φ a₀ i₀ j₀ ρ (dec₉ κ) i) ≡ (Φ a₀ i₀ j₀ ρ (dec₉ κ') i)
    Φ-eq i = trans (sym (toFun-fromFun (suc j) (Φ a₀ i₀ j₀ ρ (dec₉ κ)) i))
                   (trans (cong (λ z → toFun (suc j) z i) h)
                          (toFun-fromFun (suc j) (Φ a₀ i₀ j₀ ρ (dec₉ κ')) i))
    dec-eq : ∀ x → (at₃ (dec₉ κ) x) ≡ (at₃ (dec₉ κ') x)
    dec-eq x = Φ-inj a₀ i₀ j₀ piv ρ (dec₉ κ) (dec₉ κ') Φ-eq x
    all-eq : ∀ c → (toFun 9 κ c) ≡ (toFun 9 κ' c)
    all-eq c with combine-surjective {3} {3} c
    ... | i , l , hij = trans (sym (cong (toFun 9 κ) hij)) (trans (dec-eq (i , l)) (cong (toFun 9 κ') hij))
  count : (3 ^ 9) ≤ (3 ^ (suc j))
  count = injective⇒≤ φ-injective
  contra : (suc j) < 9 → ⊥
  contra hlt = <⇒≱ (3^-mono-< hlt) count

-- ★★ 限制到超平面的张量至少 10 项
--   0、1 项: HT 是至多一项的双线性型, 与非零见证矛盾; 2 项以上: k = j + 2 时 Φ 单射给出 j + 1 ≥ 9
hyp-le10 : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) → ((a₀ i₀ j₀) ≢ T₀) → LowerBound (HT a₀ i₀ j₀) 10
hyp-le10 a₀ i₀ j₀ piv zero ρ =
  ⊥-elim (prj-ne≢ a₀ i₀ j₀ piv (hyp-zero a₀ i₀ j₀ ρ (basis-mat (rot₃ i₀) j₀) (rot₃ i₀) j₀))
hyp-le10 a₀ i₀ j₀ piv (suc zero) ρ =
  ⊥-elim (prj-ne≢ a₀ i₀ j₀ piv (hyp-one a₀ i₀ j₀ ρ (basis-mat (rot₃ i₀) j₀) (rot₃ i₀) j₀))
hyp-le10 a₀ i₀ j₀ piv (suc (suc j)) ρ = s≤s (hyp-ge9 a₀ i₀ j₀ piv ρ)

--------------------------------------------------------------------------------
-- §6 ★★ 直线容量
--------------------------------------------------------------------------------

-- 可判定的全称量词
dec-∀ : ∀ {n} {Q : Fin n → Set} → (∀ i → Dec (Q i)) → Dec (∀ i → Q i)
dec-∀ {zero} d = yes (λ ())
dec-∀ {suc n} d with d fzero | dec-∀ (λ i → d (fsuc i))
... | yes p | yes q = yes (λ { fzero → p ; (fsuc i) → q i })
... | yes _ | no nq = no (λ h → nq (λ i → h (fsuc i)))
... | no np | _ = no (λ h → np (h fzero))

-- 与 a₀ 成比例: 在主元 (i₀ j₀) 处判定（对所有 pq: a(i₀ j₀)·a₀ pq ≡ a₀(i₀ j₀)·a pq）
LineProp : Mat₃ → Fin 3 → Fin 3 → (Pos 3 → Trit) → Set
LineProp a₀ i₀ j₀ a = ∀ p q → (a (i₀ , j₀)) ⊗ (a₀ p q) ≡ (a₀ i₀ j₀) ⊗ (a (p , q))

LineProp? : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → Dec (LineProp a₀ i₀ j₀ a)
LineProp? a₀ i₀ j₀ a = dec-∀ (λ p → dec-∀ (λ q → (a (i₀ , j₀)) ⊗ (a₀ p q) ≟ₜ (a₀ i₀ j₀) ⊗ (a (p , q))))

-- 成比例 ⟹ a x ≡ (a(i₀ j₀)·a₀(i₀ j₀)⁻¹)·a₀ x
prop-coef : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → ((a₀ i₀ j₀) ≢ T₀) → (LineProp a₀ i₀ j₀ a) →
  ∀ x → (a x) ≡ (((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) ⊗ (at₃ a₀ x))
prop-coef a₀ i₀ j₀ a piv pr (p , q) =
  sym (trans (TritSolver.solve 3 (λ u v b → (u :* v) :* b := v :* (u :* b))
                          refl (a (i₀ , j₀)) (inv3 (a₀ i₀ j₀)) (a₀ p q))
            (trans (cong (λ v → (inv3 (a₀ i₀ j₀)) ⊗ v) (pr p q)) (p-scale-cancel (a₀ i₀ j₀) (a (p , q)) piv)))

-- 成比例的首因子在限制张量上恒零: ⟨prj ν, a⟩ = c·⟨a₀, prj ν⟩ = 0
prop-vanish : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → ((a₀ i₀ j₀) ≢ T₀) → (LineProp a₀ i₀ j₀ a) →
  ∀ (ν : Mat₃) → sumX (λ x → ((at₃ (prj a₀ i₀ j₀ ν) x) ⊗ (a x))) ≡ T₀
prop-vanish a₀ i₀ j₀ a piv pr ν =
  trans (sumX-cong (λ x → cong (λ v → (at₃ (prj a₀ i₀ j₀ ν) x) ⊗ v) (prop-coef a₀ i₀ j₀ a piv pr x)))
        (trans (sumX-cong (λ x → TritSolver.solve 3 (λ u c v → u :* (c :* v) := c :* (v :* u))
                                           refl (at₃ (prj a₀ i₀ j₀ ν) x) ((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) (at₃ a₀ x)))
              (trans (sumX-scale₃ ((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) (at₃ (prj a₀ i₀ j₀ ν)) (at₃ a₀))
                    (trans (cong (λ v → ((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) ⊗ v) (prj-kernel a₀ i₀ j₀ ν))
                          (⊗-zeroʳ ((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀)))))))

-- ★★ 直线容量: ⟨3,3,3⟩ 的 r 项分解里, 首因子与 a₀ 成比例的项至多 r − 10 个
--   （成比例的项在超平面上全为零 → 丢掉后仍有分解 M25 rank-drops → 至少 10 项 ★★ hyp-le10 → N + 10 ≤ r）
line-capacity : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) (a₀ : Mat₃) (i₀ j₀ : Fin 3) →
  ((a₀ i₀ j₀) ≢ T₀) → (yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))) + 10 ≤ r
line-capacity {r} ρ a₀ i₀ j₀ piv =
  -- 右端: N + (r ∸ N) = (r ∸ N) + N = r
  subst (λ v → (yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))) + 10 ≤ v)
        (trans (+-comm (yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))) (r ∸ yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))))
               (m∸n+n≡m (yesCnt≤ (λ t → LineProp? a₀ i₀ j₀ (ra ρ t)))))
        (+-monoʳ-≤ (yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t)))
          (hyp-le10 a₀ i₀ j₀ piv _
            (rank-drops (HT a₀ i₀ j₀) (λ t → LineProp a₀ i₀ j₀ (ra ρ t)) (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))
                        (hyp-decomp ρ a₀ i₀ j₀) van)))
  where
  van : ∀ t (p : LineProp a₀ i₀ j₀ (ra ρ t)) (ν : Mat₃) → (ra (hyp-decomp ρ a₀ i₀ j₀) t ν) ≡ T₀
  van t p ν = prop-vanish a₀ i₀ j₀ (ra ρ t) piv p ν

-- 与 M25 的词汇对接: 「主元处成比例」⟺「落在 span{a₀} 里」
prop→inSpan : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → ((a₀ i₀ j₀) ≢ T₀) → (LineProp a₀ i₀ j₀ a) →
  inSpan (λ _ → at₃ a₀) a
prop→inSpan a₀ i₀ j₀ a piv pr =
  (λ _ → (a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) ,
  (λ x → trans (prop-coef a₀ i₀ j₀ a piv pr x)
               (sym (⊕-identityʳ (((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) ⊗ (at₃ a₀ x)))))

inSpan→prop : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → inSpan (λ _ → at₃ a₀) a → LineProp a₀ i₀ j₀ a
inSpan→prop a₀ i₀ j₀ a (c , e) p q =
  trans (cong (λ v → v ⊗ (a₀ p q)) at-piv)
        (trans (TritSolver.solve 3 (λ u x y → (u :* x) :* y := x :* (u :* y)) refl (c fzero) (a₀ i₀ j₀) (a₀ p q))
               (sym (cong (λ v → (a₀ i₀ j₀) ⊗ v) at-pq)))
  where
  -- a(i₀ j₀) ≡ c₀·a₀(i₀ j₀),  a(p q) ≡ c₀·a₀(p q)（去掉尾部的 T₀）
  at-piv : (a (i₀ , j₀)) ≡ ((c fzero) ⊗ (a₀ i₀ j₀))
  at-piv = trans (e (i₀ , j₀)) (⊕-identityʳ ((c fzero) ⊗ (a₀ i₀ j₀)))
  at-pq : (a (p , q)) ≡ ((c fzero) ⊗ (a₀ p q))
  at-pq = trans (e (p , q)) (⊕-identityʳ ((c fzero) ⊗ (a₀ p q)))
