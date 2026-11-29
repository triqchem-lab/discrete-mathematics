// 分类统计块内核对拍里失败的是哪一项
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
int main() {
  Group g; std::mt19937_64 rng(7);
  sovereign_f3::QuerySoA soa;
  sovereign_f3::BuildQuerySoA(g.query.Size(), [&](int i, std::uint8_t *d, std::uint8_t *t) {
    const QElem e = g.query.At(i); sovereign_f3::DigitsOfData3(e.l, d); *t = (std::uint8_t)(e.transpose ? 1 : 0); }, &soa);
  sovereign_f3::BlockOut a, b;
  long c_found = 0, c_row = 0, c_tag_sn = 0, c_key = 0, c_keytag = 0, c_size = 0, lanes = 0;
  int shown = 0;
  for (int t = 0; t < 400; ++t) {
    const int n = 1 + (int)(rng() % 9);
    Cons9 q; while (true) { q.clear(); for (int i = 0; i < n; ++i) { Vec9 v; for (int c = 0; c < 9; ++c) v.Set(c, GF<3, 1>{(std::uint8_t)(rng() % 3)}); q.push_back(v); } Cons9 chk = q; if (GaussJordanRREF<3, 1, 9>(&chk) == n) break; }
    std::uint8_t V[9][9]; for (int r = 0; r < n; ++r) for (int c = 0; c < 9; ++c) V[r][c] = q[(size_t)r][c].value;
    const int e0 = (int)(rng() % 22448);
    sovereign_f3::BlockKernelScalar(V, n, soa, e0, &a);
    sovereign_f3::BlockKernelNeon(V, n, soa, e0, &b);
    for (int p = 0; p < 16; ++p) {
      ++lanes;
      Cons9 key;
      for (int col = 0; col < 9; ++col) {
        if (a.found[col][p] != b.found[col][p]) ++c_found;
        for (int c = 0; c < 9; ++c) if (a.row[col][c][p] != b.row[col][c][p]) ++c_row;
        if (!a.found[col][p]) continue;
        Vec9 row; for (int c = 0; c < 9; ++c) row.Set(c, GF<3, 1>{a.row[col][c][p]}); key.push_back(row);
      }
      if (a.tag[p] != b.tag[p]) ++c_tag_sn;
      if ((int)key.size() != n) ++c_size;
      Cons9 ref; for (const Vec9 &v : q) ref.push_back(g.query.Apply(g.query.At(e0 + p), v));
      int rk = GaussJordanRREF<3, 1, 9>(&ref); ref.erase(ref.begin(), ref.end() - rk);
      if (key != ref) { ++c_key; if (shown++ < 2) { std::printf("n=%d e0=%d p=%d rank=%d keysize=%zu\n", n, e0, p, rk, key.size());
          for (const Vec9 &v : key) { std::printf(" key ("); for (int c = 8; c >= 0; --c) std::printf("%d", v[c].value); std::printf(")\n"); }
          for (const Vec9 &v : ref) { std::printf(" ref ("); for (int c = 8; c >= 0; --c) std::printf("%d", v[c].value); std::printf(")\n"); } } }
      if (sovereign_f3::KeyTag(key) != a.tag[p]) ++c_keytag;
    }
  }
  std::printf("lanes=%ld found=%ld row=%ld tag(scalar!=neon)=%ld size=%ld key!=ref=%ld keytag=%ld\n", lanes, c_found, c_row, c_tag_sn, c_size, c_key, c_keytag);
  return 0;
}
