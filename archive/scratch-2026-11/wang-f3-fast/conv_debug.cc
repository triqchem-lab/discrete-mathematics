// conv_debug.cc —— 检查 Mul3x3Data / Inv3x3Data 与 query.Apply 的合成约定是否一致。
#include <cstdint>
#include <cstdio>
#include <random>
#include "core/constraints.h"
#include "core/rank_f3_fast.h"
#include "problems/matrix/symmetry.h"
namespace {
using Vec9 = GFVec<3, 1, 9>;
struct P3 { static constexpr int kP = 3, kM = 1, kNA = 9; using SymmetryGroup = matrix::SymmetryGroupFq<3, 3, 3, 3>; };
using Group = P3::SymmetryGroup;
}
int main() {
  Group g;
  std::mt19937_64 rng(7);
  long bad_mul = 0, bad_inv = 0, bad_tr = 0, n = 0;
  for (int t = 0; t < 2000; ++t) {
    const auto e1 = g.query.At(static_cast<int>(rng() % 11232));
    const auto e2 = g.query.At(static_cast<int>(rng() % 11232));
    Vec9 v;
    for (int k = 0; k < 9; ++k) v.Set(k, GF<3, 1>{static_cast<std::uint8_t>(rng() % 3)});
    // 合成: L1·(L2·V) ?= (L1 L2)·V
    Vec9 a = g.query.Apply(e1, g.query.Apply(e2, v));
    Vec9 b = g.query.Apply(Group::QueryElem(sovereign_f3::Mul3x3Data(e1.l, e2.l), 0), v);
    if (memcmp(a.data.data(), b.data.data(), 9) != 0) ++bad_mul;
    // 反序也试: (L2 L1)
    Vec9 b2 = g.query.Apply(Group::QueryElem(sovereign_f3::Mul3x3Data(e2.l, e1.l), 0), v);
    if (memcmp(a.data.data(), b2.data.data(), 9) == 0) ++bad_tr;
    // 逆: L⁻¹·(L·V) ?= V
    Vec9 c = g.query.Apply(Group::QueryElem(sovereign_f3::Inv3x3Data(e1.l), 0), g.query.Apply(e1, v));
    if (memcmp(c.data.data(), v.data.data(), 9) != 0) ++bad_inv;
    ++n;
  }
  std::printf("conv: n=%ld mul_mismatch=%ld reversed_match=%ld inv_mismatch=%ld\n", n, bad_mul, bad_tr, bad_inv);
  return 0;
}
