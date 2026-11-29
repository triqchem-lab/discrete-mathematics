// hitpos_debug.cc —— 首命中下标的分布(扇出 1/4/8/32): 自己建扩展像表, 直接调 ProbeAll。
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include "core/constraints.h"
#include "core/get_f3_simd.h"
#include "core/rank_f3_fast.h"
#include "problems/matrix/symmetry.h"
namespace {
using Vec9 = GFVec<3, 1, 9>;
using Cons9 = Constraints<3, 1, 9>;
using Hash9 = ConstraintsHash<3, 1, 9>;
struct P3 { static constexpr int kP = 3, kM = 1, kNA = 9; using SymmetryGroup = matrix::SymmetryGroupFq<3, 3, 3, 3>; };
using Group = P3::SymmetryGroup;
using QElem = Group::QuerySet::Elem;
using SElem = Group::StoreSet::Elem;
Cons9 Canon(Cons9 rows) { const int r = GaussJordanRREF<3, 1, 9>(&rows); rows.erase(rows.begin(), rows.end() - r); return rows; }
Cons9 RandomSubspace(std::mt19937_64 &rng, int dim) {
  while (true) { Cons9 rows; for (int i = 0; i < dim; ++i) { Vec9 v; for (int c = 0; c < 9; ++c) v.Set(c, GF<3, 1>{static_cast<std::uint8_t>(rng() % 3)}); rows.push_back(v); }
    if (GaussJordanRREF<3, 1, 9>(&rows) != dim) continue; rows.erase(rows.begin(), rows.end() - dim); return rows; }
}
}
int main(int argc, char **argv) {
  const int reps = argc > 1 ? std::atoi(argv[1]) : 20;
  Group g;
  std::mt19937_64 rng(20261127);
  std::unordered_set<Cons9, Hash9> seen;
  std::vector<Cons9> cs;
  while (static_cast<int>(cs.size()) < reps) {
    Cons9 c = RandomSubspace(rng, 1 + static_cast<int>(rng() % 8));
    bool dup = false; Cons9 img;
    for (int i = 0; i < g.query.Size() && !dup; ++i) { img.clear(); for (const Vec9 &v : c) img.push_back(g.query.Apply(g.query.At(i), v)); if (seen.count(Canon(img))) dup = true; }
    if (dup) continue;
    for (int i = 0; i < g.query.Size(); ++i) { img.clear(); for (const Vec9 &v : c) img.push_back(g.query.Apply(g.query.At(i), v)); seen.insert(Canon(img)); }
    cs.push_back(c);
  }
  sovereign_f3::QuerySoA soa;
  sovereign_f3::BuildQuerySoA(g.query.Size(), [&](int i, std::uint8_t *d, std::uint8_t *t) { const auto e = g.query.At(i); sovereign_f3::DigitsOfData3(e.l, d); *t = static_cast<std::uint8_t>(e.transpose ? 1 : 0); }, &soa);
  for (int fan : {1, 2, 4, 8, 16, 32}) {
    std::unordered_map<Cons9, int, Hash9, std::equal_to<Cons9>> tab;
    std::vector<sovereign_f3::FlatTagTable> flat(10);
    for (const Cons9 &c : cs) {
      for (int f = 0; f < fan; ++f) {
        const QElem fe = f == 0 ? g.query.Identity() : g.query.At((static_cast<std::size_t>(f) * 3571 + 1) % 11232);
        Cons9 left; for (const Vec9 &v : c) left.push_back(g.query.Apply(fe, v));
        for (int j = 0; j < g.store.Size(); ++j) { Cons9 im; for (const Vec9 &v : left) im.push_back(g.store.Apply(g.store.At(j), v)); im = Canon(im); tab[im] = 1; flat[im.size()].Insert(sovereign_f3::KeyTag(im)); }
      }
    }
    long sum_pos = 0, n = 0, over_half = 0, miss = 0; double us = 0;
    for (int t = 0; t < 400; ++t) {
      const Cons9 &c = cs[static_cast<std::size_t>(rng() % cs.size())];
      const QElem e = g.query.At(static_cast<int>(rng() % static_cast<std::uint64_t>(g.query.Size())));
      const SElem s = g.store.At(static_cast<int>(rng() % static_cast<std::uint64_t>(g.store.Size())));
      Cons9 q; for (const Vec9 &v : c) q.push_back(g.store.Apply(s, g.query.Apply(e, v)));
      int hq = -2; SElem hs{};
      auto t0 = std::chrono::steady_clock::now();
      const int r = sovereign_f3::ProbeAll(q, soa, flat, [&](const Cons9 &key, SElem *st) -> int { auto it = tab.find(key); if (it == tab.end()) return -1; *st = 0; return it->second; }, &hq, &hs);
      us += std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - t0).count();
      if (r < 0) { ++miss; continue; }
      sum_pos += hq; ++n; if (hq > 11232) ++over_half;
    }
    std::printf("fan=%2d keys=%zu avg first-hit index=%ld (of %d), >half: %ld/%ld, miss=%ld, avg %.1f us\n", fan, tab.size(), sum_pos / std::max(1L, n), g.query.Size(), over_half, n, miss, us / 400);
  }
}
