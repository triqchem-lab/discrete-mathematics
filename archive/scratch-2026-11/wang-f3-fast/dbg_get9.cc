// 复现: q 有 9 行(dim 8 的退化归约查找 dim 9 的键)
#include <cstdint>
#include <cstdio>
#include <vector>
#include "core/constraints.h"
#include "core/get_f3_simd.h"
#include "problems/matrix/symmetry.h"
#include "search/orbit_map.h"
using Vec9 = GFVec<3, 1, 9>;
using Cons9 = Constraints<3, 1, 9>;
struct P3 { static constexpr int kP = 3, kM = 1, kNA = 9; using SymmetryGroup = matrix::SymmetryGroupFq<3, 3, 3, 3>; };
using Group = P3::SymmetryGroup;
int main(int argc, char **argv) {
  const int dim = argc > 1 ? atoi(argv[1]) : 9;   // 代表的维数
  const int qdim = argc > 2 ? atoi(argv[2]) : 9;  // 查询 q 的行数
  Group g;
  OrbitMap<P3> map(&g);
  Cons9 full;
  for (int r = 0; r < 9; ++r) { Vec9 v; v.Set(r, GF<3, 1>{1}); full.push_back(v); }
  Cons9 rep(full.end() - dim, full.end());
  map.Set(rep, 5);
  std::printf("set done (rep dim %d)\n", dim);
  Cons9 q(full.end() - qdim, full.end());
  std::printf("q rows=%zu\n", q.size()); std::fflush(stdout);
  const int r = map.Get(q, nullptr, nullptr);
  std::printf("Get -> %d\n", r);
  return 0;
}
