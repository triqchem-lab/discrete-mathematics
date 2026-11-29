# 把生成的 §5（s5.agda）与 §6–§7（s6.agda）拼到手写文件（m45_s1.agda）的 §5 标记处。可重复执行。
p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
MARK = "--------------------------------------------------------------------------------\n-- §5 ★ 展平 9 的证书格式"
i = s.index(MARK)
head = s[:i]
s5 = open('/tmp/hk2/probe-rank3/m45/gen/s5.agda', encoding='utf-8').read()
s6 = open('/tmp/hk2/probe-rank3/m45/gen/s6.agda', encoding='utf-8').read()
s = head + s5 + s6
for a, b in (("open import Data.Fin.Properties using (remQuot-combine)\n",
              "open import Data.Fin.Properties using (remQuot-combine; combine-surjective)\n"),
             ("remQuot-combine(Data.Fin.Properties)", "remQuot-combine·combine-surjective(Data.Fin.Properties)"),
             ("open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL; SL-eval)\n",
              "open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL; SL-eval; SL-cong)\n")):
    if s.count(b) == 1 and s.count(a) == 0:
        continue
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('拼接后', s.count('\n') + 1, '行')
