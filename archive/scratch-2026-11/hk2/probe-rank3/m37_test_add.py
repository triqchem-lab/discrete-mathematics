#!/usr/bin/env python3
# 把 M37 的文件检查加进 M36 的测试文件（M37 没有新 oracle: 数值内容 = M36 oracle 的乙）
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
pairs = [
 # 路径常量
 ('AGDA = os.path.join(LIN, "Matrix3HyperplaneGF3.agda")\n',
  'AGDA = os.path.join(LIN, "Matrix3HyperplaneGF3.agda")\nAGDA_L11 = os.path.join(LIN, "TensorRankLower11GF3.agda")\n'),
 # 文档串
 ("             prop→inSpan / inSpan→prop（与 M25 的词汇对接）\n",
  "             prop→inSpan / inSpan→prop（与 M25 的词汇对接）\n"
  "  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankLower11GF3.agda (M37, 立项书 F-T6b)\n"
  "             ★★ rank-lower-11₃ : ∀ r → RankLE₃ 3 r → 11 ≤ r（全空间下界; 库内此前是展平的 9）、★ Ψ-inj、★★ full-le11\n"),
 ("  4. 两轨的数字一致: 切片秩 = 3·rank(A) 全枚举; Laderman 的 23 个首因子两两不成比例\n"
  "     （23 条直线, 每条 1 项）, 9 个标准基矩阵都是它的首因子, 离线矩阵 E(0,1)+E(1,0) 上 N = 0;\n"
  "     检查件里的具体读数（切片、投影）在这里用 Python 复算一遍。\n",
  "  4. 两轨的数字一致: 切片秩 = 3·rank(A) 全枚举; Laderman 的 23 个首因子两两不成比例\n"
  "     （23 条直线, 每条 1 项）, 9 个标准基矩阵都是它的首因子, 离线矩阵 E(0,1)+E(1,0) 上 N = 0;\n"
  "     检查件里的具体读数（切片、投影）在这里用 Python 复算一遍。\n"
  "  5. M37（全空间下界 11）: 没有新的数值内容（它的最小秩事实就是上面的切片秩 ≥ 3）, 只守文件在盘上、\n"
  "     主签名在、零 postulate / REWRITE / 洞。负对照「展平下界排除不了 9 项、新界排除得了」在检查件\n"
  "     ~/work/checks/CheckTensorRankLower11.agda 里（chk-flatten-accepts-9 / chk-no-9）。\n"),
 # 新测试
 ("    # ---- 4. 两轨对账: 检查件里的读数用 Python 复算 ---------------------------\n",
  "    def test_agda_lower11_file_and_signatures(self):\n"
  "        self.assertTrue(os.path.exists(AGDA_L11), AGDA_L11)\n"
  "        text = read(AGDA_L11)\n"
  "        code = strip_comments(text)\n"
  "        for name in (\"FT\", \"full-zero\", \"full-one\", \"Ψ\", \"Ψ-inj\", \"full-ge9\", \"full-le11\", \"rank-lower-11\", \"rank-lower-11₃\",\n"
  "                     \"check-lower-laderman-11\", \"bläser₃→11\"):\n"
  "            self.assertTrue(sig_in(text, name), \"签名缺失: \" + name)\n"
  "        self.assertNotIn(\"postulate\", code)\n"
  "        self.assertNotIn(\"{-# REWRITE\", text)\n"
  "        self.assertIsNone(re.search(r\"(^|[\\s(=])\\?($|[\\s)])\", code, re.M), \"发现洞\")\n"
  "        self.assertIn(\"0 postulate / 0 REWRITE 规则 / 0 洞\", text)\n"
  "        # 复用的都是 M36 的件; 不重新定义 T₀≢T₁（库内已有）\n"
  "        self.assertIn(\"using (SL; SL-not-2; SL-diff; rank-slice; SL-sumX; at₃; basis-mat; ⊕T₂; neg≡T₂⊗)\", text)\n"
  "        self.assertNotIn(\"T₀≢T₁ :\", text)\n"
  "\n"
  "    # ---- 4. 两轨对账: 检查件里的读数用 Python 复算 ---------------------------\n"),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:50], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
