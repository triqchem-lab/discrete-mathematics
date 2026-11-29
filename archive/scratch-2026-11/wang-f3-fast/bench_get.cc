// bench_get.cc — OrbitMap::Get 单次探针的三部分计时（F₃, ⟨3,3,3⟩）: 群作用 Apply / RREF / 哈希查找。
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <random>
#include <unordered_map>
#include <vector>

#include "core/constraints.h"
#include "core/rank_f3_fast.h"
#include "problems/matrix/symmetry.h"

using Problem = matrix::SymmetryGroupFq<3, 3, 3, 3>;
using Vec = GFVec<3, 1, 9>;
using Cons = Constraints<3, 1, 9>;

int main() {
  Problem g;
  std::mt19937_64 rng(1);
  // 随机 7 维子空间的规范形
  Cons q;
  for (int i = 0; i < 7; ++i) {
    Vec v{};
    for (int c = 0; c < 9; ++c) v.Set(c, GF<3, 1>{static_cast<std::uint8_t>(rng() % 3)});
    q.push_back(v);
  }
  int rank = GaussJordanRREF<3, 1, 9>(&q);
  q.erase(q.begin(), q.end() - rank);
  std::printf("q rows=%zu\n", q.size());

  // 一张有 45k 条目的表（模拟 dim 7 的 45279 个键）
  std::unordered_map<Cons, int, ConstraintsHash<3, 1, 9>> table(1 << 17);
  for (int i = 0; i < 45279; ++i) {
    Cons k;
    for (int r = 0; r < 7; ++r) {
      Vec v{};
      for (int c = 0; c < 9; ++c) v.Set(c, GF<3, 1>{static_cast<std::uint8_t>(rng() % 3)});
      k.push_back(v);
    }
    table.emplace(k, i);
  }

  const int qs = g.query.Size();
  constexpr int kReps = 40;
  volatile std::uint64_t sink = 0;
  std::vector<Vec> image;
  image.reserve(16);

  // (a) Apply 全部 22464 个 query 元素 × 7 行
  auto t0 = std::chrono::steady_clock::now();
  for (int rep = 0; rep < kReps; ++rep) {
    for (int i = 0; i < qs; ++i) {
      const auto e = g.query.At(i);
      for (const Vec &v : q) sink += g.query.Apply(e, v)[0].value;
    }
  }
  auto t1 = std::chrono::steady_clock::now();
  // (b) RREF（快路径分发器）
  for (int rep = 0; rep < kReps; ++rep) {
    for (int i = 0; i < qs; ++i) {
      Cons cpy = q;
      cpy.push_back(q[0]);
      sink += GaussJordanRREF<3, 1, 9>(&cpy);
    }
  }
  auto t2 = std::chrono::steady_clock::now();
  // (b') 通用 RREF
  for (int rep = 0; rep < kReps; ++rep) {
    for (int i = 0; i < qs; ++i) {
      Cons cpy = q;
      cpy.push_back(q[0]);
      sink += GaussJordanEliminationFq<3, 1, 9>(&cpy);
    }
  }
  auto t3 = std::chrono::steady_clock::now();
  // (c) 哈希 + 查找
  std::uint64_t hits = 0;
  for (int rep = 0; rep < kReps; ++rep) {
    for (int i = 0; i < qs; ++i) {
      auto it = table.find(q);
      if (it != table.end()) ++hits;
    }
  }
  auto t4 = std::chrono::steady_clock::now();
  // (d) 整个探针: 7 次 Apply + RREF + erase + hash + find
  for (int rep = 0; rep < kReps; ++rep) {
    for (int i = 0; i < qs; ++i) {
      const auto e = g.query.At(i);
      image.clear();
      for (const Vec &v : q) image.push_back(g.query.Apply(e, v));
      const int r = GaussJordanRREF<3, 1, 9>(&image);
      image.erase(image.begin(), image.end() - r);
      auto it = table.find(image);
      if (it != table.end()) ++hits;
    }
  }
  auto t5 = std::chrono::steady_clock::now();
  const double n = static_cast<double>(kReps) * qs;
  auto ns = [](auto d) { return std::chrono::duration<double, std::nano>(d).count(); };
  std::printf("per probe: Apply(7 rows) %.0f ns | RREF fast %.0f ns | RREF generic %.0f ns | hash+find %.0f ns | whole probe %.0f ns  (hits %llu, sink %llu)\n",
              ns(t1 - t0) / n, ns(t2 - t1) / n, ns(t3 - t2) / n, ns(t4 - t3) / n, ns(t5 - t4) / n,
              (unsigned long long)hits, (unsigned long long)sink);
  return 0;
}
