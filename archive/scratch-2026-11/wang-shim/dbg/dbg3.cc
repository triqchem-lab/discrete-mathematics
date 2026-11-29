// dbg3.cc — 轨道大小守恒检验(仅调试用, 不入库)。
// 对证书里每条轨道代表 c: 数 (Q,S) ∈ Query×Store 中满足 Q·c ≡ S·c(子空间相等)的对数。
// 每个稳定子元素 h ∈ Stab(c) 恰有 z 个这样的分解(z = Query ∩ Store 的大小), 故
//   |Stab(c)| = pairs / z,  |orbit(c)| = |H| / |Stab(c)|,  |H| = |Query|·|Store| / z。
// 各维 Σ|orbit(c)| 必须等于该维子空间总数 [NA choose d]_P(高斯二项系数), 否则枚举器漏了轨道。
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "core/certificate.pb.h"
#include "core/constraints.h"
#include "core/proto_io.h"
#include "problems/chosen_problem.h"

using Problem = ChosenProblem;
static constexpr int P = Problem::kP, M = Problem::kM, NA = Problem::kNA;
static constexpr int Q = Problem::kQ;
static_assert(M == 1, "dbg3 assumes prime fields");
using Vec = GFVec<P, M, NA>;
using Cons = Constraints<P, M, NA>;
using Group = typename Problem::SymmetryGroup;
using Hash = ConstraintsHash<P, M, NA>;
using Set = std::unordered_set<Cons, Hash>;

static Cons canon(Cons c) {
  const int r = GaussJordanRREF<P, M, NA>(&c);
  c.erase(c.begin(), c.end() - r);
  return c;
}

// [n choose k]_q 精确值(__int128), 要求结果 < 2^63。
static uint64_t GaussianBinomial(int n, int k, uint64_t q) {
  __int128 num = 1, den = 1;
  for (int i = 0; i < k; ++i) {
    uint64_t a = 1;
    for (int t = 0; t < n - i; ++t) a *= q;  // q^(n-i)
    uint64_t b = 1;
    for (int t = 0; t <= i; ++t) b *= q;  // q^(i+1)
    num *= static_cast<__int128>(a - 1);
    den *= static_cast<__int128>(b - 1);
  }
  if (num % den != 0) {
    std::fprintf(stderr, "GaussianBinomial: not divisible\n");
    return 0;
  }
  return static_cast<uint64_t>(num / den);
}

int main(int argc, char **argv) {
  std::setvbuf(stderr, nullptr, _IONBF, 0);
  const std::string path = argc > 1 ? argv[1] : "/tmp/wang-run/f3_orbits.pb.txt";
  const bool transpose_query = Problem::SymmetryGroup::kCubic;  // 仅用于打印
  Group g;
  const int qs = g.query.Size(), ss = g.store.Size();
  // 中心大小: 标量矩阵同时在 Query 与 Store 中。P=2 时中心平凡, 否则为 P-1 … 取实测:
  // 直接数 Query ∩ Store 比较麻烦, 这里用 |Stab| 必须整除 |H| 的约束反推: 对 dim=0 的
  // 全零约束(稳定子 = 全群)有 pairs0 = |Query|·|Store| / z_total … 简化: 用单位元性质,
  // z = #{λ : λI 同时是 Query 与 Store 的元素} = (P == 2 ? 1 : P - 1)。
  const uint64_t z = (P == 2) ? 1 : static_cast<uint64_t>(P - 1);
  const uint64_t h_order = static_cast<uint64_t>(qs) * ss / z;
  std::fprintf(stderr, "P=%d NA=%d query=%d store=%d z=%llu |H|=%llu cubic=%d\n", P, NA, qs, ss,
               (unsigned long long)z, (unsigned long long)h_order, (int)transpose_query);

  const pb::Certificate cert = ReadProtoFromFile<pb::Certificate>(path);
  std::fprintf(stderr, "cert: %s tensors=%d\n", cert.problem_name().c_str(), cert.constrained_tensors_size());
  std::vector<uint64_t> sum(NA + 1, 0), cnt(NA + 1, 0);
  int bad = 0;
  for (const pb::ConstrainedTensor &rt : cert.constrained_tensors()) {
    const Cons c = ConstraintsFromBytes<P, M, NA>(rt.constraints());
    const int d = static_cast<int>(c.size());
    std::unordered_map<Cons, uint64_t, Hash> a(1 << 15);  // 标准形 -> 产生它的 Q 的个数
    for (int i = 0; i < qs; ++i) {
      Cons img;
      img.reserve(c.size());
      for (const Vec &v : c) img.push_back(g.query.Apply(g.query.At(i), v));
      ++a[canon(img)];
    }
    uint64_t pairs = 0;
    for (int j = 0; j < ss; ++j) {
      Cons img;
      img.reserve(c.size());
      for (const Vec &v : c) img.push_back(g.store.Apply(g.store.At(j), v));
      const auto it = a.find(canon(img));
      if (it != a.end()) pairs += it->second;
    }
    if (pairs % z != 0) {
      std::fprintf(stderr, "index=%d dim=%d: pairs=%llu not divisible by z\n", rt.index(), d,
                   (unsigned long long)pairs);
      ++bad;
      continue;
    }
    const uint64_t stab = pairs / z;
    if (stab == 0 || h_order % stab != 0) {
      std::fprintf(stderr, "index=%d dim=%d: stab=%llu does not divide |H|\n", rt.index(), d,
                   (unsigned long long)stab);
      ++bad;
      continue;
    }
    const uint64_t orbit = h_order / stab;
    sum[d] += orbit;
    ++cnt[d];
  }
  int incomplete_dims = 0;
  for (int d = 0; d <= NA; ++d) {
    const uint64_t total = GaussianBinomial(NA, d, Q);
    const bool ok = sum[d] == total;
    if (!ok) ++incomplete_dims;
    std::fprintf(stderr, "dim=%d orbits=%llu sum_orbit=%llu total=%llu %s%s\n", d,
                 (unsigned long long)cnt[d], (unsigned long long)sum[d], (unsigned long long)total,
                 ok ? "OK" : "MISMATCH", sum[d] > total ? " (OVER)" : " (UNDER)");
  }
  std::fprintf(stderr, "bad=%d incomplete_dims=%d\n", bad, incomplete_dims);
  return 0;
}
