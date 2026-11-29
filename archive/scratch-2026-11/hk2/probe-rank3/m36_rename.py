#!/usr/bin/env python3
# 改名: neg-⊗-comm → neg-⊗-order; Φ → Φₕ（只改标识符 Φ, 不动 Φ-inj 之外的东西）
import re, sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
n1 = s.count('neg-⊗-comm')
s = s.replace('neg-⊗-comm', 'neg-⊗-order')
s, n2 = re.subn(r'(?<![A-Za-zΑ-ω₀-₉ʰ-ʷ])Φ(?=[^A-Za-zΑ-ω₀-₉ʰ-ʷ])|Φ(?=-inj)', 'Φₕ', s)
open(p, 'w', encoding='utf-8').write(s)
print('neg-⊗-comm ×%d, Φ ×%d → %d 字节, %d 行; 残留 Φ:', (n1, n2, len(s.encode('utf-8')), s.count('\n') + 1, len(re.findall(r'Φ(?!ₕ)', s))))
