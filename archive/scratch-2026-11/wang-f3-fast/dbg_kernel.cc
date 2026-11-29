// 单样本调试: 并排打印 标量块内核 / NEON 块内核 / 框架逐个计算(query.Apply + GaussJordanRREF)
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>
#include "core/constraints.h"
#include "core/get_f3_simd.h"
#include "core/rank_f3_fast.h"
#include "problems/matrix/symmetry.h"
using Vec9 = GFVec<3, 1, 9>;
using Cons9 = Constraints<3, 1, 9>;
using Group = matrix::SymmetryGroupFq<3, 3, 3, 3>;
using QElem = Group::QuerySet::Elem;
static void Show(const char *tag, const Cons9 &k) {
  std::printf("%s [", tag);
  for (const Vec9 &v : k) { std::printf(" ("); for (int c = 8; c >= 0; --c) std::printf("%d", v[c].value); std::printf(")"); }
  std::printf("] tag=%u\n", k.empty() ? 0 : sovereign_f3::KeyTag(k));
}
int main(int argc, char **argv) {
  const unsigned long seed = argc > 1 ? std::strtoul(argv[1], nullptr, 10) : 1;
  const int n = argc > 2 ? atoi(argv[2]) : 3;
  const int e0 = argc > 3 ? atoi(argv[3]) : 100;
  const int lane = argc > 4 ? atoi(argv[4]) : 0;
  Group g;
  std::mt19937_64 rng(seed);
  sovereign_f3::QuerySoA soa;
  sovereign_f3::BuildQuerySoA(g.query.Size(), [&](int i, std::uint8_t *d, std::uint8_t *t) {
    const QElem e = g.query.At(i); sovereign_f3::DigitsOfData3(e.l, d); *t = (std::uint8_t)(e.transpose ? 1 : 0);
  }, &soa);
  Cons9 q;
  while (true) {
    q.clear();
    for (int i = 0; i < n; ++i) { Vec9 v; for (int c = 0; c < 9; ++c) v.Set(c, GF<3, 1>{(std::uint8_t)(rng() % 3)}); q.push_back(v); }
    Cons9 chk = q; if (GaussJordanRREF<3, 1, 9>(&chk) == n) break;
  }
  std::uint8_t V[9][9];
  for (int r = 0; r < n; ++r) for (int c = 0; c < 9; ++c) V[r][c] = q[(size_t)r][c].value;
  std::printf("q (n=%d):", n); Show(" ", q);
  sovereign_f3::BlockOut a, b;
  sovereign_f3::BlockKernelScalar(V, n, soa, e0, &a);
  sovereign_f3::BlockKernelNeon(V, n, soa, e0, &b);
  const QElem e = g.query.At(e0 + lane);
  std::printf("elem %d: l=%u tr=%u digits:", e0 + lane, e.l, e.transpose);
  for (int k = 0; k < 9; ++k) std::printf(" %d", soa.d[k][e0 + lane]);
  std::printf("\n");
  for (int col = 0; col < 9; ++col) {
    if (!a.found[col][lane] && !b.found[col][lane]) continue;
    std::printf("col %d found s=%d n=%d | scalar:", col, a.found[col][lane], b.found[col][lane]);
    for (int c = 8; c >= 0; --c) std::printf("%d", a.row[col][c][lane]);
    std::printf(" neon:");
    for (int c = 8; c >= 0; --c) std::printf("%d", b.row[col][c][lane]);
    std::printf("\n");
  }
  std::printf("tags scalar=%u neon=%u\n", a.tag[lane], b.tag[lane]);
  Cons9 img; for (const Vec9 &v : q) img.push_back(g.query.Apply(e, v));
  std::printf("image rows (framework Apply):"); Show(" ", img);
  Cons9 ref = img; int rk = GaussJordanRREF<3, 1, 9>(&ref); ref.erase(ref.begin(), ref.end() - rk);
  Show("framework RREF", ref);
  return 0;
}
