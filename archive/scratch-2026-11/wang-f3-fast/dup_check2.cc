// dup_check2.cc —— 实验(第二版): 逐字镜像 rank_lower_bound_backtracking.h 的递归, 加跟踪输出,
// 看 [c, c] 这种重复约束在回溯搜索里到底走不走得到、Get 返回什么。
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <numeric>
#include <vector>

#include "core/constraints.h"
#include "problems/cyclic/problem.h"
#include "search/orbit_map.h"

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

std::vector<Vec3> minimal;
int target = 0, max_depth = 0, lookups = 0;
const OrbitMap<Prob> *g_map = nullptr;
int verbose_top = -1, cur_top = -1;

std::string Show(const Cons3 &c) {
  std::string s;
  for (const Vec3 &v : c) {
    s += "[";
    for (int k = 0; k < 3; ++k) s += std::to_string(v[k].value);
    s += "]";
  }
  return s;
}

int Rec(int max_idx, Cons3 *chain, int depth_indent) {
  ++lookups;
  const size_t dfs_size = chain->size();
  int self = 0;
  std::vector<uint32_t> masks(uint32_t(1) << (dfs_size - 1));
  std::iota(masks.begin(), masks.end(), 0u);
  std::sort(masks.begin(), masks.end(), [](uint32_t a, uint32_t b) {
    return std::popcount(a) < std::popcount(b);
  });
  for (uint32_t mask : masks) {
    Cons3 c;
    for (uint32_t m = mask; m != 0; m &= m - 1) c.push_back((*chain)[std::countr_zero(m)]);
    c.push_back(chain->back());
    int r = g_map->Get(c, nullptr, nullptr);
    const int val = std::popcount(mask) + 1 + r;
    if (cur_top <= verbose_top) {
      std::printf("%*smask=%u ext=%s -> map=%d val=%d\n", depth_indent, "", mask, Show(c).c_str(), r, val);
    }
    self = std::max<int>(self, val);
    if (self >= target) {
      if (cur_top <= verbose_top) std::printf("%*s  => reaches target %d, return\n", depth_indent, "", target);
      return self;
    }
  }
  if (static_cast<int>(dfs_size) == max_depth) return self;
  int child = std::numeric_limits<int>::max();
  for (int i = 0; i <= max_idx; ++i) {
    chain->push_back(minimal[i]);
    int v = Rec(i, chain, depth_indent + 2);
    chain->pop_back();
    child = std::min(child, v);
    if (child <= self) {
      if (cur_top <= verbose_top) std::printf("%*s  child %d -> %d <= self %d, break\n", depth_indent, "", i, v, self);
      break;
    }
  }
  return std::max(self, child);
}
} // namespace

int main(int argc, char **argv) {
  const int r1 = argc > 1 ? std::atoi(argv[1]) : 5;
  const int r0 = argc > 2 ? std::atoi(argv[2]) : 3;
  verbose_top = argc > 3 ? std::atoi(argv[3]) : 1;
  Prob::SymmetryGroup g;
  OrbitMap<Prob> map(&g);
  g_map = &map;
  for (int v = 1; v < 27; ++v) {
    const Vec3 a = VecOf(v);
    if (a.LeadingNonzero() != GF<3, 1>::One()) continue;
    map.Set(Cons3{a}, r1);
    for (int w = 1; w < 27; ++w) {
      const Vec3 b = VecOf(w);
      if (b.LeadingNonzero() != GF<3, 1>::One()) continue;
      Cons3 two{a, b};
      if (GaussJordanRREF<3, 1, 3>(&two) != 2) continue;
      map.Set(two, r0);
    }
  }
  Cons3 full{VecOf(1), VecOf(3), VecOf(9)};
  GaussJordanRREF<3, 1, 3>(&full);
  map.Set(full, 0);
  for (int v = 1; v < 27; ++v) {
    const Vec3 a = VecOf(v);
    if (a.LeadingNonzero() == GF<3, 1>::One()) minimal.push_back(a);
  }
  std::printf("minimal=%zu\n", minimal.size());
  // 直接问 Get: 重复行 [c, c] 返回什么?
  {
    Cons3 dup{minimal[2], minimal[2]};
    const int r = map.Get(dup, nullptr, nullptr);
    std::printf("Get([c2,c2]) = %d   (Get([c2]) = %d, Get([c2,c1]) = %d)\n", r,
                map.Get(Cons3{minimal[2]}, nullptr, nullptr),
                map.Get(Cons3{minimal[2], minimal[1]}, nullptr, nullptr));
  }
  for (int known = r1; known <= r1 + 2; ++known) {
    target = known + 1;
    max_depth = known;
    int root = std::numeric_limits<int>::max();
    lookups = 0;
    for (size_t i = 0; i < minimal.size(); ++i) {
      cur_top = static_cast<int>(i);
      Cons3 chain{minimal[i]};
      const int v = Rec(static_cast<int>(i), &chain, 2);
      if (i <= static_cast<size_t>(verbose_top)) std::printf("top %zu: chain=%s -> %d\n", i, Show(chain).c_str(), v);
      root = std::min(root, v);
    }
    std::printf("known=%d -> root=%d (lookups=%d) %s\n", known, root, lookups, root > known ? "IMPROVED" : "no improvement");
  }
  return 0;
}
