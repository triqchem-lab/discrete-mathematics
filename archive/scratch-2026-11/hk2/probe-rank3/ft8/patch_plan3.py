p = '/Users/zesheng/work/discrete-mathematics/docs/plan/matrix-rank-line-plan.md'
s = open(p, encoding='utf-8').read()
pairs = [
 ("| F-T8a | **引理补齐 + d = 2 全部进内核**: M49 一般 mask 的回溯树（取代 M47）、M50 直线界、M51 d = 2 的 6 条回溯条目（8 / 11 / 13 / 14 / 16 / 17 ≥ 8 / 10 / 11 / 10 / 11 / 12）; 余 3 条直线与 7 个展平面（界 6、9）待做, forced 平面已有（M41） | **进行中**: 回溯 6 条 ✅（PROVEN §三十四） |",
  "| F-T8a | **引理补齐 + 1 ≤ d ≤ 2 的 17 条全部进内核**: M49 一般 mask 的回溯树（取代 M47）、M50 直线界、M51 d = 2 的 6 条回溯条目（8 / 11 / 13 / 14 / 16 / 17 ≥ 8 / 10 / 11 / 10 / 11 / 12）、M52 y-展平的子矩阵证书、M53 3 条直线（≥ 3 / 6 / 9）与 7 个展平平面（4 / 6 ≥ 6, 7 / 9 / 10 / 12 / 15 ≥ 9）; forced 平面 M41 | ✅ **完成**（PROVEN §三十四、§三十五） |"),
 ("d = 2 的 6 条回溯条目进内核（M50 / M51）; 盘点与分步见下方「F-T8 执行计划」:",
  "d = 2 的 6 条回溯条目进内核（M50 / M51）, 同日收口: 3 条直线与 7 个展平面（M52 / M53）, **1 ≤ d ≤ 2 的 17 条全部是内核定理**; 盘点与分步见下方「F-T8 执行计划」:"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
