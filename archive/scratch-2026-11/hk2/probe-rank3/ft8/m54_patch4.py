import re
p = 'TensorRankTransportGF3.agda'
s = open(p, encoding='utf-8').read()
# 改名: 避免与库内同名不同型的定义混淆
n = {}
n['·₃'] = len(re.findall(r'·₃', s)); s = re.sub(r'·₃', 'mm₃', s)
# `_·₃_` 的中缀用法 `X ·₃ Y` → `mm₃ X Y`: 先处理定义行与类型
s = s.replace("_mm₃_ : Mat₃ → Mat₃ → Mat₃\n(X mm₃ Y) i j = sumFin (λ k → (X i k) ⊗ (Y k j))",
              "mm₃ : Mat₃ → Mat₃ → Mat₃\nmm₃ X Y i j = sumFin (λ k → (X i k) ⊗ (Y k j))")
# 中缀表达式 → 前缀 (按括号深度从内到外处理)
def fix(text):
    # 反复找最内层的 `A mm₃ B`, 其中 A、B 是原子的括号表达式或标识符
    atom = r"(?:\((?:[^()]|\([^()]*\))*\)|[A-Za-z_][^\s()]*|[α-ωΑ-Ω][^\s()]*)"
    pat = re.compile(r"(?<![^\s(])(" + atom + r") mm₃ (" + atom + r")")
    prev = None
    while prev != text:
        prev = text
        text = pat.sub(lambda m: "(mm₃ %s %s)" % (m.group(1), m.group(2)), text, count=1)
    return text
s = fix(s)
n['unpos'] = len(re.findall(r'\bunpos\b', s)); s = re.sub(r'\bunpos\b', 'unpos₉', s)
n['collapseʳ'] = s.count('collapseʳ'); s = s.replace('collapseʳ', 'pin-⊗ʳ')
n['collapseˡ'] = s.count('collapseˡ'); s = s.replace('collapseˡ', 'pin-⊗ˡ')
open(p, 'w', encoding='utf-8').write(s)
print(n)
