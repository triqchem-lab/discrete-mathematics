
--------------------------------------------------------------------------------
-- §3. 见证
--------------------------------------------------------------------------------

-- ★ 3×3 矩阵乘法张量在 GF(3) 上有一个 23 项秩分解
rank-laderman : RankLE₃ 3 23
rank-laderman = record
  { ra = raL
  ; rb = rbL
  ; rc = rcL
  ; rank-eq = rank-eqL
  }

-- 与展平下界配对: n = 3 处 9 ≤ r ≤ 23（库内两方向的全部内容）
rank-lower-laderman : 3 * 3 ≤ 23
rank-lower-laderman = rank-lower 3 23 rank-laderman

--------------------------------------------------------------------------------
-- §4. 证书数值 / 节省 / 阈值
--------------------------------------------------------------------------------

-- 数值由 oracle 发射（先算后验, 不手算）:
--   3^17 = 129140163, 23^6 = 148035889, 差 = 18895726
--   23^7 = 3404825447, 3^20 = 3486784401, 3^20 − 23^7 − 1 = 81958953
cert-laderman : 3 ^ 17 ≤ 23 ^ 6
cert-laderman = m≤m+n (3 ^ 17) 18895726

cert-laderman-strict : 23 ^ 7 < 3 ^ 20
cert-laderman-strict = m≤m+n (suc (23 ^ 7)) 81958953

1≤3 : 1 ≤ 3
1≤3 = s≤s z≤n

-- ★ 对一切 p/q ≥ 20/7, GF(3) 上有严格节省: 取 n = 3^(7q)、r = 23^(7q)
--   r ^ q = (23^7)^(q²) < (3^20)^(q²) ≤ 3^(7qp) = n ^ p
--   （结构与 TensorRankUpperGF3.strassen-saving 相同, 换一组证书）
laderman-saving : ∀ p q → 0 < q → 20 * q ≤ 7 * p → Saving₃ p q
laderman-saving p (suc q′) h sq =
  (3 ^ (7 * suc q′)) , (23 ^ (7 * suc q′)) , n≥2 , rank-pow rank-laderman (7 * suc q′) , saving
  where
  Q : ℕ
  Q = suc q′ * suc q′

  hQ : 0 < Q
  hQ = s≤s z≤n

  n≥2 : 2 ≤ 3 ^ (7 * suc q′)
  n≥2 = ≤-trans 2≤3 (pow-exp-mono 3 1 (7 * suc q′) 1≤3 one≤7q)
    where
    2≤3 : 2 ≤ 3
    2≤3 = s≤s (s≤s z≤n)
    -- 7 * suc q′ 按定义就是 suc (q′ + 6 * suc q′)
    one≤7q : 1 ≤ 7 * suc q′
    one≤7q = s≤s z≤n

  e1 : (23 ^ (7 * suc q′)) ^ suc q′ ≡ (23 ^ 7) ^ Q
  e1 = trans (^-*-assoc 23 (7 * suc q′) (suc q′))
         (trans (cong (λ t → 23 ^ t) (*-assoc 7 (suc q′) (suc q′)))
                (sym (^-*-assoc 23 7 Q)))

  st : (23 ^ 7) ^ Q < (3 ^ 20) ^ Q
  st = pow-base-< Q (23 ^ 7) (3 ^ 20) hQ cert-laderman-strict

  -- stdlib 的 _*_ 是左结合: a * b * c 读作 (a * b) * c
  e3 : 7 * p * suc q′ ≡ 7 * suc q′ * p
  e3 = trans (*-assoc 7 p (suc q′))
        (trans (cong (λ t → 7 * t) (*-comm p (suc q′)))
               (sym (*-assoc 7 (suc q′) p)))

  e2 : (3 ^ 20) ^ Q ≡ 3 ^ (20 * suc q′ * suc q′)
  e2 = trans (^-*-assoc 3 20 Q) (cong (λ t → 3 ^ t) (sym (*-assoc 20 (suc q′) (suc q′))))

  mo : 3 ^ (20 * suc q′ * suc q′) ≤ 3 ^ (7 * suc q′ * p)
  mo = pow-exp-mono 3 (20 * suc q′ * suc q′) (7 * suc q′ * p) 1≤3
         (≤-trans (*-monoˡ-≤ (suc q′) sq) (≤-reflexive e3))

  e4 : 3 ^ (7 * suc q′ * p) ≡ (3 ^ (7 * suc q′)) ^ p
  e4 = sym (^-*-assoc 3 (7 * suc q′) p)

  saving : (23 ^ (7 * suc q′)) ^ suc q′ < (3 ^ (7 * suc q′)) ^ p
  saving = ≤-<-trans (≤-reflexive e1)
             (<-≤-trans st (≤-trans (≤-reflexive e2) (≤-trans mo (≤-reflexive e4))))

-- 可读实例: ω₃ ≤ 20/7（由 (3,23) 见证）
saving-laderman-20-7 : Saving₃ 20 7
saving-laderman-20-7 = laderman-saving 20 7 (s≤s z≤n) (≤-reflexive (*-comm 20 7))

-- ★ (3,23) 这个见证从不越过 17/6: 若 6p < 17q, 则 23^q < 3^p 不可能
--   23^(6q) < 3^(6p) ≤ 3^(17q) ≤ (23^6)^q = 23^(6q), 矛盾（第一步用 h, 后两步用证书）
laderman-not-below : ∀ p q → 6 * p < 17 * q → (23 ^ q) < (3 ^ p) → ⊥
laderman-not-below p q h17 h = <-irrefl refl goal
  where
  s1 : (23 ^ q) ^ 6 < (3 ^ p) ^ 6
  s1 = pow-base-< 6 (23 ^ q) (3 ^ p) (s≤s z≤n) h

  e1 : (23 ^ q) ^ 6 ≡ (23 ^ 6) ^ q
  e1 = trans (^-*-assoc 23 q 6)
        (trans (cong (λ t → 23 ^ t) (*-comm q 6))
               (sym (^-*-assoc 23 6 q)))

  e2 : (3 ^ p) ^ 6 ≡ 3 ^ (6 * p)
  e2 = trans (^-*-assoc 3 p 6) (cong (λ t → 3 ^ t) (*-comm p 6))

  s4 : 3 ^ (6 * p) ≤ 3 ^ (17 * q)
  s4 = pow-exp-mono 3 (6 * p) (17 * q) 1≤3 (<⇒≤ h17)

  s5 : 3 ^ (17 * q) ≤ (23 ^ 6) ^ q
  s5 = ≤-trans (≤-reflexive (sym (^-*-assoc 3 17 q)))
        (^-monoˡ-≤ q cert-laderman)

  goal : (23 ^ q) ^ 6 < (23 ^ q) ^ 6
  goal = <-≤-trans s1 (≤-trans (≤-reflexive e2) (≤-trans s4 (≤-trans s5 (≤-reflexive (sym e1)))))

--------------------------------------------------------------------------------
-- §5. 与 Strassen 的张量积
--------------------------------------------------------------------------------

-- 秩相乘（M16-C）: (2,7) × (3,23) → (6,161)——混合尺寸的见证仍在谓词里
rank-mixed : RankLE₃ 6 161
rank-mixed = rank-mul rank-strassen rank-laderman
