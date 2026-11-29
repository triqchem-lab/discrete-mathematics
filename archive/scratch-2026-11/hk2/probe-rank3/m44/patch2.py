p = '/tmp/hk2/probe-rank3/m44/gen_m44.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (a[:70], s.count(a))
    s = s.replace(a, b)


# 1) 构造器: L（λ 体）
rep("""def CG(f, p):
    return '(cong ' + f + ' ' + p + ')'
""", """def CG(f, p):
    return '(cong ' + f + ' ' + p + ')'


def L(binders, body):
    return '(λ ' + binders + ' → ' + body + ')'
""")
# 2) block 的函数体与 rank-eq′ 的函数体由代码构造
BUILD = r'''
# ---- DiagBlock 里的两条函数体（括号全部由构造器生成）----
FA = "(fa (combine p j) c)"
FB = "(fb (combine p j) (a , b))"
FC = "(fc (combine p j) (k' , k))"
CP = "((coef p) ⊗ (c (t p)))"
COREP = "(core c a b k' p)"
BK = "(δc b k)"
ST1 = CG(L("q", TA("q", TA(FB, FC))), "(read-a p j c)")
ST2 = CG(L("q", TA(CP, TA("q", FC))), "(read-b p j a b)")
ST3 = CG(L("q", TA(CP, TP(TA("(δc a (v p))", "(δc b j)"), "q"))), "(read-c p j k' k)")
READCHAIN = TR(ST1, ST2, ST3)
BLOCKBODY = ("(trans (sumFin-cong (λ j → " + READCHAIN + ")\n"
             + " " * 18 + "(trans (sumFin-cong (λ j → @TERM@)) (inner " + COREP + " b k)))")
RANKEQ = ("(trans (sumFin-combine P 3 (λ i → (fa i c) ⊗ ((fb i (a , b)) ⊗ (fc i (k' , k)))))\n"
          + " " * 10 + "(trans (sumFin-cong (block c a b k' k))\n"
          + " " * 18 + "(trans (sumFin-⊗ʳ (λ p → " + COREP + ") " + BK + ")\n"
          + " " * 26 + "(trans (cong (λ q → q ⊗ " + BK + ") (sumFin-cong (λ p → @CORE@)))\n"
          + " " * 34 + "(trans (cong (λ q → q ⊗ " + BK + ") (H c k' a))\n"
          + " " * 42 + "(sym (SL-eval (par B c) a b k' k)))))))")
for _t in (ST1, ST2, ST3, READCHAIN, BLOCKBODY, RANKEQ):
    assert _t.count('(') == _t.count(')'), _t[:80]

'''
rep("T20 = TABLE('bas₂₀', 4, [F[t] for (_, _, _, t) in ROWS20])",
    BUILD + "T20 = TABLE('bas₂₀', 4, [F[t] for (_, _, _, t) in ROWS20])")
# 3) 模板里换成占位符
i0 = s.index("  block c a b k' k p =\n    trans (sumFin-cong (λ j → trans (cong (λ q → q ⊗ ((fb (combine p j) (a , b))")
i1 = s.index("  -- ★ P·3 项分解")
s = s[:i0] + "  block c a b k' k p = @BLOCKBODY@\n\n" + s[i1:]
i0 = s.index("    rank-eq′ c (a , b) (k' , k) =\n      trans (sumFin-combine P 3")
i1 = s.index("--------------------------------------------------------------------------------\n-- §2 轨道 20: 12 项分解")
s = s[:i0] + "    rank-eq′ c (a , b) (k' , k) = @RANKEQ@\n\n" + s[i1:]
rep("REP = {'@TERM@': TERM, '@CORE@': CORE, '@P20@': P20, '@P5@': P5,",
    "REP = {'@TERM@': TERM, '@CORE@': CORE, '@P20@': P20, '@P5@': P5, '@BLOCKBODY@': BLOCKBODY, '@RANKEQ@': RANKEQ,")
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok', len(s.encode()))
