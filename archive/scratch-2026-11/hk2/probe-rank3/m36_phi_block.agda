-- Φ: 主元坐标 + 第 2 项起（到第 j+1 项）的系数（k = j + 2 项分解里, 丢掉前两项）
Φ : ∀ {j} (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) (suc (suc j))) (ν : Mat₃) →
  Fin (suc j) → Trit
Φ a₀ i₀ j₀ ρ ν fzero = ν i₀ j₀
Φ a₀ i₀ j₀ ρ ν (fsuc i) = ra (rank-tail (rank-tail ρ)) i ν

-- ★ Φ 单射: 坐标相同的两个 ν, 差分只剩被丢掉的两项（★ SL-not-2）, 投影后的差为零; 主元坐标再把它复原
Φ-inj : ∀ {j} (a₀ : Mat₃) (i₀ j₀ : Fin 3) → ((a₀ i₀ j₀) ≢ T₀) →
  (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) (suc (suc j))) (ν ν' : Mat₃) →
  (∀ i → (Φ a₀ i₀ j₀ ρ ν i) ≡ (Φ a₀ i₀ j₀ ρ ν' i)) → ∀ x → (at₃ ν x) ≡ (at₃ ν' x)
Φ-inj {j} a₀ i₀ j₀ piv ρ ν ν' hyp (p , q) = ⊖-zero→≡ (ν p q) (ν' p q) diff
  where
  h₀ : (ν i₀ j₀) ≡ (ν' i₀ j₀)
  h₀ = hyp fzero
  -- 分解在第 0、1 项处连拆两次（M25 的 rank-tail）: 第 0 项、第 1 项、其余 j 项
  ρ₁ : RankLE Mat₃ (Pos 3) (Out 3) (restTerms ρ) (suc j)
  ρ₁ = rank-tail ρ
  ρ₂ : RankLE Mat₃ (Pos 3) (Out 3) (restTerms ρ₁) j
  ρ₂ = rank-tail ρ₁
  t₀ : Mat₃ → Pos 3 → Out 3 → Trit
  t₀ u y z = firstTerm ρ u y z
  t₁ : Mat₃ → Pos 3 → Out 3 → Trit
  t₁ u y z = firstTerm ρ₁ u y z
  S : Mat₃ → Pos 3 → Out 3 → Trit
  S u y z = restTerms ρ₁ u y z
  split : ∀ u y z → (HT a₀ i₀ j₀ u y z) ≡ ((t₀ u y z) ⊕ ((t₁ u y z) ⊕ (S u y z)))
  split u y z = trans (head-tail ρ u y z) (cong (λ v → (t₀ u y z) ⊕ v) (head-tail ρ₁ u y z))
  -- 其余 j 项的读法: 第 i 个系数就是原分解的第 i+2 个首因子
  t₀-Read : ∀ u y z → (t₀ u y z) ≡ ((ra ρ fzero u) ⊗ ((rb ρ fzero y) ⊗ (rc ρ fzero z)))
  t₀-Read u y z = refl
  t₁-Read : ∀ u y z → (t₁ u y z) ≡ ((ra ρ (fsuc fzero) u) ⊗ ((rb ρ (fsuc fzero) y) ⊗ (rc ρ (fsuc fzero) z)))
  t₁-Read u y z = refl
  S-Read : ∀ u y z → (S u y z) ≡ sumFin (λ i → ((ra ρ₂ i u) ⊗ ((rb ρ₂ i y) ⊗ (rc ρ₂ i z))))
  S-Read u y z = refl
  hi : ∀ i → (ra ρ₂ i ν) ≡ (ra ρ₂ i ν')
  hi i = hyp (fsuc i)
  -- (a) 其余 j 项的差分为零
  S≡ : ∀ y z → (S ν y z) ≡ (S ν' y z)
  S≡ y z = trans (S-Read ν y z) (trans (sumFin-cong (λ i → cong (λ c → c ⊗ ((rb ρ₂ i y) ⊗ (rc ρ₂ i z))) (hi i))) (sym (S-Read ν' y z)))
  Sa : ∀ y z → ((S ν y z) ⊕ (T₂ ⊗ (S ν' y z))) ≡ T₀
  Sa y z = trans (cong (λ v → (S ν y z) ⊕ (T₂ ⊗ v)) (S≡ y z)) (⊕T₂ (S ν y z))
  -- 两项的权: a ⊕ 2·a′, 左右向量不变
  ww : Fin 2 → Trit
  ww fzero = (ra ρ fzero ν) ⊕ (T₂ ⊗ (ra ρ fzero ν'))
  ww (fsuc fzero) = (ra ρ (fsuc fzero) ν) ⊕ (T₂ ⊗ (ra ρ (fsuc fzero) ν'))
  pp : Fin 2 → Pos 3 → Trit
  pp fzero = rb ρ fzero
  pp (fsuc fzero) = rb ρ (fsuc fzero)
  qq : Fin 2 → Out 3 → Trit
  qq fzero = rc ρ fzero
  qq (fsuc fzero) = rc ρ (fsuc fzero)
  -- (b) 被丢掉的一项, 差分是一个秩一项
  Db₀ : ∀ (u : Fin 2) (A B : Mat₃) y z →
    ((ra ρ u A) ⊗ ((rb ρ u y) ⊗ (rc ρ u z))) ⊕ (T₂ ⊗ ((ra ρ u B) ⊗ ((rb ρ u y) ⊗ (rc ρ u z)))) ≡
    (((ra ρ u A) ⊕ (T₂ ⊗ (ra ρ u B))) ⊗ ((rb ρ u y) ⊗ (rc ρ u z)))
  Db₀ u A B y z = sym (⊗-distribʳ-⊕ (ra ρ u A) (T₂ ⊗ (ra ρ u B)) ((rb ρ u y) ⊗ (rc ρ u z)))
  -- (c) 合起来: HT ν − HT ν' = (t₀ ν − t₀ ν') ⊕ ((t₁ ν − t₁ ν') ⊕ T₀), 是两个秩一项之和
  two : ∀ y z → ((HT a₀ i₀ j₀ ν y z) ⊕ (T₂ ⊗ (HT a₀ i₀ j₀ ν' y z))) ≡
                  sumFin (λ u → ((ww u) ⊗ ((pp u y) ⊗ (qq u z))))
  two y z =
    trans (cong (λ v → v ⊕ (T₂ ⊗ (HT a₀ i₀ j₀ ν' y z))) (split ν y z))
    (trans (cong (λ v → ((t₀ ν y z) ⊕ ((t₁ ν y z) ⊕ (S ν y z))) ⊕ (T₂ ⊗ v)) (split ν' y z))
    (trans (TritSolver.solve 7 (λ a b c a' b' c' t → (a :+ (b :+ c)) :+ (t :* (a' :+ (b' :+ c')))
                                                  := (a :+ (t :* a')) :+ ((b :+ (t :* b')) :+ (c :+ (t :* c'))))
                              refl (t₀ ν y z) (t₁ ν y z) (S ν y z) (t₀ ν' y z) (t₁ ν' y z) (S ν' y z) T₂)
    (trans (cong (λ v → ((t₀ ν y z) ⊕ (T₂ ⊗ (t₀ ν' y z))) ⊕ (((t₁ ν y z) ⊕ (T₂ ⊗ (t₁ ν' y z))) ⊕ v)) (Sa y z))
           (trans (cong (λ v → v ⊕ (((t₁ ν y z) ⊕ (T₂ ⊗ (t₁ ν' y z))) ⊕ T₀)) (Db₀ fzero ν ν' y z))
                  (trans (cong (λ v → ((ww fzero) ⊗ ((pp fzero y) ⊗ (qq fzero z))) ⊕ (v ⊕ T₀))
                                (Db₀ (fsuc fzero) ν ν' y z))
                         (sym (sum₂ (λ u → (ww u) ⊗ ((pp u y) ⊗ (qq u z))))))))))
  -- (d) 左边又是 SL (prj ν₀): 切片对系数向量线性, 投影也线性
  lhs : ∀ y z → ((HT a₀ i₀ j₀ ν y z) ⊕ (T₂ ⊗ (HT a₀ i₀ j₀ ν' y z))) ≡ (SL (prj a₀ i₀ j₀ ν₀) y z)
  lhs y z =
    trans (sym (SL-diff (prj a₀ i₀ j₀ ν) (prj a₀ i₀ j₀ ν') y z))
          (SL-cong dν (prj a₀ i₀ j₀ ν₀) y z (λ i j' → sym (prj-lin a₀ i₀ j₀ ν ν' i j')))
    where
    dν : Mat₃
    dν i j' = (prj a₀ i₀ j₀ ν i j') ⊕ (T₂ ⊗ (prj a₀ i₀ j₀ ν' i j'))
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

