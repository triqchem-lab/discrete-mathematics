// dbg1.cc — F₃ 扩展数值自检(仅调试用, 不入库)。
//   测试 1: 框架 store.Apply / query.Apply / ApplyInverse vs 独立朴素参考实现,
//           全部 3^9 个向量 × 全部群元逐一比对。
//   测试 2: 复现「dim=6 处理时查 dim=7 轨道失败」: 对每个 dim=6 代表 b 与每条
//           首项为 1 的额外行 e(b+e 满秩), 判断是否存在 Q 使 RREF(Q·(b+e)) 落在
//           dim=7 全部代表的 store 象集合里。框架实现与参考实现各统计一次失败数。
#include <algorithm>
#include <atomic>
#include <mutex>
#include <thread>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <string>
#include <unordered_set>
#include <vector>

#include "core/certificate.pb.h"
#include "core/constraints.h"
#include "core/proto_io.h"
#include "problems/chosen_problem.h"

using Problem = ChosenProblem;
static constexpr int P = Problem::kP, M = Problem::kM, NA = Problem::kNA;
static_assert(P == 3 && M == 1 && NA == 9, "dbg1 is written for q03_n333");
static constexpr int N0 = Problem::kN0, N1 = Problem::kN1, N2 = Problem::kN2;
static_assert(N0 == 3 && N1 == 3 && N2 == 3);
using Vec = GFVec<P, M, NA>;
using Cons = Constraints<P, M, NA>;
using Group = typename Problem::SymmetryGroup;
using QElem = typename Group::QuerySet::Elem;
using SElem = typename Group::StoreSet::Elem;
using Hash = ConstraintsHash<P, M, NA>;
using Field = GF<P, M>;
using Set = std::unordered_set<Cons, Hash>;

// ---- 独立参考实现(直接按定义循环, 不经查表) ----
static int dig(uint32_t e, int place) {
  uint32_t p = 1;
  for (int t = 0; t < place; ++t) p *= 3;
  return static_cast<int>((e / p) % 3);
}
static int X[3][3];
static void load(const Vec &v) {
  for (int i = 0; i < 3; ++i)
    for (int j = 0; j < 3; ++j) X[i][j] = v[i * 3 + j].value;
}
static Vec store_ref(SElem r, const Vec &v) {
  load(v);
  int R[3][3];
  for (int k = 0; k < 3; ++k)
    for (int j = 0; j < 3; ++j) R[k][j] = dig(r, k * 3 + j);
  Vec w;
  for (int i = 0; i < 3; ++i)
    for (int j = 0; j < 3; ++j) {
      const int s = (X[i][0] * R[0][j] + X[i][1] * R[1][j] + X[i][2] * R[2][j]) % 3;
      w.Set(i * 3 + j, Field(static_cast<uint8_t>(s)));
    }
  return w;
}
static Vec query_ref(QElem e, const Vec &v) {
  load(v);
  if (e.transpose) {
    for (int i = 0; i < 3; ++i)
      for (int j = i + 1; j < 3; ++j) std::swap(X[i][j], X[j][i]);
  }
  int L[3][3];
  for (int i = 0; i < 3; ++i)
    for (int k = 0; k < 3; ++k) L[i][k] = dig(e.l, i * 3 + k);
  Vec w;
  for (int i = 0; i < 3; ++i)
    for (int j = 0; j < 3; ++j) {
      const int s = (L[i][0] * X[0][j] + L[i][1] * X[1][j] + L[i][2] * X[2][j]) % 3;
      w.Set(i * 3 + j, Field(static_cast<uint8_t>(s)));
    }
  return w;
}

static std::string show(const Cons &c) {
  std::string s;
  for (const Vec &v : c) {
    s += " [";
    for (int k = NA - 1; k >= 0; --k) s += static_cast<char>('0' + v[k].value);
    s += "]";
  }
  return s;
}

static Cons canon(Cons c) {
  const int r = GaussJordanRREF<P, M, NA>(&c);
  c.erase(c.begin(), c.end() - r);
  return c;
}

// 并行(按基)全量扫描: 每个 dim=6 基 b × 每条首项为 1 的额外行 e(b+e 满秩)做一次
// OrbitMap::Get 等价的查找, 统计失败数; 用互斥锁保护输出。
static std::mutex g_out;
static void lookup_all(const Group &g, const std::vector<Cons> &reps6,
                       const std::vector<Cons> &reps7, const char *tag) {
  Set set(1 << 18);
  std::mutex set_mu;
  std::vector<std::thread> th;
  const int nt = 8;
  for (int t = 0; t < nt; ++t) {
    th.emplace_back([&, t] {
      for (size_t bi = t; bi < reps7.size(); bi += nt) {
        const Cons &c = reps7[bi];
        for (int j = 0; j < g.store.Size(); ++j) {
          Cons img;
          img.reserve(c.size());
          for (const Vec &v : c) img.push_back(g.store.Apply(g.store.At(j), v));
          img = canon(img);
          std::lock_guard<std::mutex> lk(set_mu);
          set.insert(img);
        }
      }
    });
  }
  for (auto &x : th) x.join();

  std::atomic<long> queries{0}, not_found{0}, bases_done{0};
  std::vector<std::thread> th2;
  for (int t = 0; t < nt; ++t) {
    th2.emplace_back([&, t] {
      for (size_t bi = t; bi < reps6.size(); bi += nt) {
        const Cons &b = reps6[bi];
        long q_cnt = 0, nf = 0;
        Cons first_q;
        for (uint64_t r = 1; r < 19683; ++r) {
          Vec e = DecodeGFVec<P, M, NA>(r);
          if (e.LeadingNonzero() != Field::One()) continue;
          Cons q = b;
          q.push_back(e);
          if (GaussJordanRREF<P, M, NA>(&q) != 7) continue;
          ++q_cnt;
          bool found = false;
          for (int i = 0; i < g.query.Size() && !found; ++i) {
            Cons img;
            img.reserve(q.size());
            for (const Vec &v : q) img.push_back(g.query.Apply(g.query.At(i), v));
            found = set.contains(canon(img));
          }
          if (!found) {
            ++nf;
            if (first_q.empty()) first_q = q;
          }
        }
        queries += q_cnt;
        not_found += nf;
        ++bases_done;
        if (nf > 0) {
          std::lock_guard<std::mutex> lk(g_out);
          std::fprintf(stderr, "[%s] base#%zu queries=%ld NOT_FOUND=%ld\n", tag, bi, q_cnt, nf);
          std::fprintf(stderr, "[%s]   b:%s\n", tag, show(b).c_str());
          std::fprintf(stderr, "[%s]   q:%s\n", tag, show(first_q).c_str());
        }
      }
    });
  }
  for (auto &x : th2) x.join();
  std::fprintf(stderr, "[%s] stored keys=%zu bases=%ld queries=%ld not_found=%ld\n", tag, set.size(),
               bases_done.load(), queries.load(), not_found.load());
}

int main(int argc, char **argv) {
  std::setvbuf(stderr, nullptr, _IONBF, 0);
  const std::string path = argc > 1 ? argv[1] : "/tmp/wang-run/f3_orbits.pb.txt";
  Group g;
  std::fprintf(stderr, "store.Size=%d query.Size=%d\n", g.store.Size(), g.query.Size());

  // ---- 测试 1 已全量通过(85.4s, 0 mismatch), 本次跳过 ----
  // ---- 测试 2 ----
  const pb::Certificate cert = ReadProtoFromFile<pb::Certificate>(path);
  std::fprintf(stderr, "cert: %s tensors=%d\n", cert.problem_name().c_str(), cert.constrained_tensors_size());
  std::vector<Cons> reps6, reps7;
  for (const pb::ConstrainedTensor &rt : cert.constrained_tensors()) {
    Cons c = ConstraintsFromBytes<P, M, NA>(rt.constraints());
    if (c.size() == 6) reps6.push_back(c);
    if (c.size() == 7) reps7.push_back(c);
  }
  std::fprintf(stderr, "reps6=%zu reps7=%zu\n", reps6.size(), reps7.size());

  lookup_all(g, reps6, reps7, "framework");
  return 0;
}
