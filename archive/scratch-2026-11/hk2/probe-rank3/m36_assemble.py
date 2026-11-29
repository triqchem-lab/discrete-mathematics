#!/usr/bin/env python3
# M36 组装: 新头 + 已编译通过的 §1–§2（原样保留）+ 新尾部（§3–§6）。
# 尾部 = part1 + part2, 先对两份文本做定点修正（每处断言恰好出现一次）, 再拼装、自检括号平衡与半截残留。
import sys

SRC = sys.argv[1]            # 仓库里的模块（含已通过的 §1–§2）
TMP = '/tmp/hk2/probe-rank3'


def fix(path, pairs):
    s = open(path, encoding='utf-8').read()
    for old, new in pairs:
        assert s.count(old) == 1, (path, old[:70], s.count(old))
        s = s.replace(old, new)
    return s


p1 = fix(TMP + '/m36_tail_part1.agda', [
    # Φ-inj 结论: ν − ν' ≡ 0 直接给 ν ≡ ν'（原来多写了 sym）
    ("Φ-inj {j} a₀ i₀ j₀ piv ρ ν ν' hyp (p , q) = sym (⊖-zero→≡ (ν' p q) (ν p q) diff)\n",
     "Φ-inj {j} a₀ i₀ j₀ piv ρ ν ν' hyp (p , q) = ⊖-zero→≡ (ν p q) (ν' p q) diff\n"),
    # 差分矩阵取 ν − ν'（与 SL-lin / prj-lin 的加式顺序一致）
    ("  ν₀ : Mat₃\n  ν₀ i j' = (ν' i j') ⊕ (T₂ ⊗ (ν i j'))\n",
     "  ν₀ : Mat₃\n  ν₀ i j' = (ν i j') ⊕ (T₂ ⊗ (ν' i j'))\n"),
    # prj-inj: 第三步就是 h p q 本身（不是 sym）
    ("          (trans (cong (λ v → ((a₀ i₀ j₀) ⊗ (ν p q)) ⊕ v) zero-δδ) (sym (h p q)))\n",
     "          (trans (cong (λ v → ((a₀ i₀ j₀) ⊗ (ν p q)) ⊕ v) zero-δδ) (h p q))\n"),
])

p2 = fix(TMP + '/m36_tail_part2.agda', [
    # SL-cong 的参数顺序是 A B y z 证明
    ("  lhs y z = trans (sym (SL-diff a₀ i₀ j₀ ν ν' y z)) (SL-cong dν dν₀ (λ i j' → sym (prj-lin a₀ i₀ j₀ ν ν' i j')) y z)\n",
     "  lhs y z =\n"
     "    trans (sym (SL-diff a₀ i₀ j₀ ν ν' y z))\n"
     "          (SL-cong dν dν₀ y z (λ i j' → sym (prj-lin a₀ i₀ j₀ ν ν' i j')))\n"),
])

tail = p1 + p2
head = open(TMP + '/m36_head.agda', encoding='utf-8').read()
src = open(SRC, encoding='utf-8').read()
a = src.index('-- §1 切片: 系数向量与张量在第一变元上缩合')
a = src.rindex('-----', 0, a)            # 回到分隔线
body = src[a:]
assert 'SL-not-2 A w p q h i j =' in body and body.rstrip().endswith('(det-sum₂ w p q i j))))') is False

out = head + body.rstrip('\n') + '\n\n' + tail
for bad in ('ra σ', 'postulate', 'TODO', '???', '{-# REWRITE'):
    n = out.count(bad)
    assert n == (1 if bad == 'postulate' else 0), (bad, n)   # postulate 只允许出现在头部那句「0 postulate」
with open(SRC, 'w', encoding='utf-8') as fh:
    fh.write(out)
print('→ %d 字节, %d 行（头 %d / §1–§2 %d / 尾 %d 行）' % (
    len(out.encode('utf-8')), out.count('\n') + 1, head.count('\n'), body.count('\n'), tail.count('\n')))
