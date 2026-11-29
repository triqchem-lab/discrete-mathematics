// dup_check.cc —— 实验: 回溯搜索对「重复约束」(同一条候选行在链里出现两次) 怎么处理?
// 用小问题 cyclic<3,1,3>(A 空间 3 维: 13 条直线, 13 张平面)。构造 OrbitMap: 全部 1 维子空间界 r1,
// 全部 2 维子空间界 r0, 对基 = {} 跑 RankLowerBoundBacktracking::Search(known)。
//   known = r1 + 1 时, 不利用重复行能证到的上限是 r1 + 1(1 + 直线的界) —— 应当返回 0(无改进)。
//   若返回 r1 + 2, 说明 [c, c] 被当成两条约束计了 2 次。
#include <cstdint>
#include <cstdio>

#include "core/constraints.h"
#include "problems/cyclic/problem.h"
#include "search/orbit_map.h"
#include "search/rank_lower_bound_backtracking.h"

namespace {
using Prob = cyclic::Problem<3, 1, 3>;
using Vec3 = GFVec<3, 1, 3>;
using Cons3 = Constraints<3, 1, 3>;

Vec3 VecOf(int v) {
  Vec3 a;
  for (int k = 0; k < 3; ++k) {
    a.Set(k, GF<3, 1>{static_cast<std::uint8_t>(v % 3)});
    v /= 3;
  }
  return a;
}
} // namespace

int main(int argc, char **argv) {
  const int r1 = argc > 1 ? std::atoi(argv[1]) : 5; // 直线的界
  const int r0 = argc > 2 ? std::atoi(argv[2]) : 3; // 平面的界
  const uint64_t steps = argc > 3 ? std::strtoull(argv[3], nullptr, 10) : 100000;
  Prob::SymmetryGroup g;
  OrbitMap<Prob> map(&g);
  long lines = 0, planes = 0;
  for (int v = 1; v < 27; ++v) {
    const Vec3 a = VecOf(v);
    if (a.LeadingNonzero() != GF<3, 1>::One()) continue;
    map.Set(Cons3{a}, r1);
    ++lines;
    for (int w = 1; w < 27; ++w) {
      const Vec3 b = VecOf(w);
      if (b.LeadingNonzero() != GF<3, 1>::One()) continue;
      Cons3 two{a, b};
      if (GaussJordanRREF<3, 1, 3>(&two) != 2) continue;
      map.Set(two, r0);
      ++planes;
    }
  }
  { // 全空间(dim 3): 界 0, 真实 DP 里 dim = NA 的那条轨道
    Cons3 full{VecOf(1), VecOf(3), VecOf(9)};
    const int fr = GaussJordanRREF<3, 1, 3>(&full);
    std::printf("full rank=%d\n", fr);
    map.Set(full, 0);
  }
  std::printf("lines=%ld planes=%ld\n", lines, planes);
  Cons3 base;
  for (int known = r1; known <= r1 + 2; ++known) {
    auto [rank, proof, trace] =
        RankLowerBoundBacktracking<Prob>::Search(base, map, known, steps, 2000000);
    std::printf("r1=%d r0=%d known=%d -> rank=%d proof_size=%u trace=%zu\n", r1, r0, known, rank,
                proof.proof_size(), trace.Size());
  }
  return 0;
}
