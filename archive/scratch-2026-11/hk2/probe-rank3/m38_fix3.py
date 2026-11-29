#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
old = ("                            (trans (cong (λ v → (sumFin (λ v → ((sb s v y) ⊗ (sc s v z)))) ⊕ v)) (high y z))\n"
       "                                  (⊕-identityʳ (sumFin (λ v → ((sb s v y) ⊗ (sc s v z)))))))))\n"
       "  -- ↑ 这一行多了一个右括号是占位说明, 见下方修正: 实际写成\n"
       "  --     trans (cong (λ v → (sumFin (λ v → …)) ⊕ v) (high y z)) (⊕-identityʳ …)\n")
new = ("                            (trans (cong (λ v → (sumFin (λ v → ((sb s v y) ⊗ (sc s v z)))) ⊕ v) (high y z))\n"
       "                                  (⊕-identityʳ (sumFin (λ v → ((sb s v y) ⊗ (sc s v z))))))))\n")
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('cleaned; 占位注释残留:', '占位' in s)
