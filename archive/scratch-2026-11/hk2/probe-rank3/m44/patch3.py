p = '/tmp/hk2/probe-rank3/m44/gen_m44.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (a[:70], s.count(a))
    s = s.replace(a, b)


# ---- 构造部分: 每一步都是具名引理, 签名由构造器生成 ----
i0 = s.index('# ---- DiagBlock 里的两条函数体（括号全部由构造器生成）----')
i1 = s.index("T20 = TABLE('bas₂₀', 'Fin 3'")
BUILD = r'''# ---- DiagBlock 的具名引理（签名与函数体的括号全部由构造器生成）----
FA = "(fa (combine p j) c)"
FB = "(fb (combine p j) (a , b))"
FC = "(fc (combine p j) (k' , k))"
CP = "((coef p) ⊗ (c (t p)))"
DVA, DBJ, DKU, DKJ = "(δc a (v p))", "(δc b j)", "(δc k' (u p))", "(δc k j)"
COREP, BK = "(core c a b k' p)", "(δc b k)"
TR_LHS = TA(FA, TA(FB, FC))
TR_RHS = TA(CP, TP(TA(DVA, DBJ), TA(DKU, DKJ)))
TE_RHS = TA(COREP, TA(DBJ, DKJ))
X_P = TA(CP, TA(DKU, DVA))
BINDER = "c a b k' k p"
ST1 = CG(L("q", TA("q", TA(FB, FC))), "(read-a p j c)")
ST2 = CG(L("q", TA(CP, TA("q", FC))), "(read-b p j a b)")
ST3 = CG(L("q", TA(CP, TP(TA(DVA, DBJ), "q"))), "(read-c p j k' k)")
READCHAIN = TR(ST1, ST2, ST3)
# 环表达式（镜像上面的项）
CFCT = R('(coef p)', '(c (t p))')
TERM_RING = SOLVE('cf ct dv bj du kj', R('cf', 'ct'), R('cf', 'ct'), '') if False else None
BLOCKBODY = ("(trans (sumFin-cong (λ j → term-read " + BINDER + " j))\n"
             + " " * 10 + "(trans (sumFin-cong (λ j → term-eq " + BINDER + " j)) (inner " + COREP + " b k)))")
RANKEQ = ("(trans (sumFin-combine P 3 (λ i → (fa i c) ⊗ ((fb i (a , b)) ⊗ (fc i (k' , k)))))\n"
          + " " * 6 + "(trans (sumFin-cong (block " + BINDER + "))\n"
          + " " * 14 + "(trans (sumFin-⊗ʳ (λ p → " + COREP + ") " + BK + ")\n"
          + " " * 22 + "(trans (cong (λ q → q ⊗ " + BK + ") (sumFin-cong (λ p → core-eq c a b k' p)))\n"
          + " " * 30 + "(trans (cong (λ q → q ⊗ " + BK + ") (H c k' a))\n"
          + " " * 38 + "(sym (SL-eval (par B c) a b k' k)))))))")
for _t in (ST1, ST2, ST3, READCHAIN, BLOCKBODY, RANKEQ):
    assert _t.count('(') == _t.count(')'), _t[:80]

'''
s = s[:i0] + BUILD + s[i1:]

# ---- 模板: DiagBlock 的主体整体替换 ----
i0 = s.index("  read-c : ∀ p j k' k → (fc (combine p j) (k' , k))")
i1 = s.index("--------------------------------------------------------------------------------\n-- §2 轨道 20: 12 项分解")
BODY = r'''  read-c : ∀ p j k' k → (fc (combine p j) (k' , k)) ≡ ((δc k' (u p)) ⊗ (δc k j))
  read-c p j k' k = cong (λ q → (δc k' (u (proj₁ q))) ⊗ (δc k (proj₂ q))) (remQuot-combine p j)

  -- 一个块之内、与 j 无关的那部分
  core : (Fin n → Trit) → Fin 3 → Fin 3 → Fin 3 → Fin P → Trit
  core c a b k' p = @CP@ ⊗ (@DVA@ ⊗ @DKU@)

  -- 一个块之内、列 j 上: [b = j] 与 [k = j] 同时成立只有 j = b = k, 所以 Σ_j C ⊗ ([b = j] ⊗ [k = j]) = C ⊗ [b = k]
  inner : ∀ (C : Trit) (b k : Fin 3) → sumFin (λ j → C ⊗ ((δc b j) ⊗ (δc k j))) ≡ (C ⊗ (δc b k))
  inner C b k =
    trans (sumFin-scale C (λ j → (δc b j) ⊗ (δc k j)))
          (cong (λ q → C ⊗ q) (trans (sumFin-δ (λ j → δc k j) b) (δc-sym k b)))

  -- 一项: 把 combine 处的三个因子读出来
  term-read : ∀ c a b k' k p j → @TR_LHS@ ≡ @TR_RHS@
  term-read c a b k' k p j = @READCHAIN@

  -- 一项: 提出与 j 无关的部分
  term-eq : ∀ c a b k' k p j → @TR_RHS@ ≡ @TE_RHS@
  term-eq c a b k' k p j = @TERM@

  -- 一个块: 属于块 p 的那一行加起来, 等于 core ⊗ [b = k]
  block : ∀ c a b k' k p →
    sumFin (λ j → @FA@ ⊗ (@FB@ ⊗ @FC@)) ≡ (@COREP@ ⊗ @BK@)
  block @BINDER@ = @BLOCKBODY@

  -- 块的核心就是 H 的求和项（两个 δ 换了次序）
  core-eq : ∀ c a b k' p → @COREP@ ≡ @X_P@
  core-eq c a b k' p = @CORE@

  -- ★ P·3 项分解
  dec : RankLE (Fin n → Trit) (Pos 3) (Out 3) (TB B) (P * 3)
  dec = record { ra = fa ; rb = fb ; rc = fc ; rank-eq = rank-eq′ }
    where
    rank-eq′ : ∀ c y z → sumFin (λ i → (fa i c) ⊗ ((fb i y) ⊗ (fc i z))) ≡ (TB B c y z)
    rank-eq′ c (a , b) (k' , k) = @RANKEQ@

'''
s = s[:i0] + BODY + s[i1:]
rep("REP = {'@TERM@': TERM, '@CORE@': CORE, '@P20@': P20, '@P5@': P5, '@BLOCKBODY@': BLOCKBODY, '@RANKEQ@': RANKEQ,",
    "REP = {'@TERM@': TERM, '@CORE@': CORE, '@P20@': P20, '@P5@': P5, '@BLOCKBODY@': BLOCKBODY, '@RANKEQ@': RANKEQ, '@READCHAIN@': READCHAIN,\n"
    "       '@CP@': CP, '@DVA@': DVA, '@DKU@': DKU, '@TR_LHS@': TR_LHS, '@TR_RHS@': TR_RHS, '@TE_RHS@': TE_RHS, '@COREP@': COREP, '@BK@': BK,\n"
    "       '@FA@': FA, '@FB@': FB, '@FC@': FC, '@X_P@': X_P, '@BINDER@': BINDER,")
# @BINDER@ 在签名里以 ∀ 开头: 需要写成 "c a b k' k p"（签名行里我直接写了 ∀ c a b k' k p →）, 模板里 block 的签名已手写; 占位符只在函数体行用
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok', len(s.encode()))
