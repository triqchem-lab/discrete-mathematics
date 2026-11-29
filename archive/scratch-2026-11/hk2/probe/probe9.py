# 探针第九步（会话级）: 类型无关的放宽问题 + 模拟退火。
# 放宽: 19 个点对所有子空间满足 N(W) ≤ g(dim W), g 取「通用类型」的上限 (3,4,5,5,6,7,8,12)。
# 这既不是容量约束的必要条件也不是充分条件, 而是「如果连这个都做不到, 就只能靠稀有类型」的探路石。
import math
import random
import sys
import time

sys.path.insert(0, '/tmp/hk2/probe')
import probe3 as P3

G = (3, 4, 5, 5, 6, 7, 8, 12)


class Tool(P3.Tool):
    def caps(self, points, g=G):
        self.p.stdin.write('E %d %s %s\n' % (len(points), ' '.join(map(str, g)), ' '.join(''.join(map(str, p)) for p in points)))
        self.p.stdin.flush()
        res = {}
        for _ in range(2):
            line = self.p.stdout.readline()
            if not line:
                raise RuntimeError('tool died')
            f = line.split()
            res[f[0]] = [int(x) for x in f[1:]]
        return res['Z'][0], res['Z'][1], res['ED']


def random_point(rng):
    while True:
        v = tuple(rng.randrange(3) for _ in range(9))
        if any(v):
            return v


def fresh(rng, pts, i):
    while True:
        v = random_point(rng)
        if v not in pts:
            return v


def anneal(tool, rng, steps, t0=4.0, t1=0.15, log_every=500):
    pts = []
    while len(pts) < 19:
        v = random_point(rng)
        if v not in pts:
            pts.append(v)
    cur = tool.caps(pts)
    score = cur[0] + 0.25 * cur[1]
    best = (score, list(pts), cur)
    acc = 0
    hist = []
    for s in range(steps):
        T = t0 * (t1 / t0) ** (s / max(1, steps - 1))
        i = rng.randrange(19)
        old = pts[i]
        pts[i] = fresh(rng, pts, i)
        new = tool.caps(pts)
        ns = new[0] + 0.25 * new[1]
        if ns <= score or rng.random() < math.exp((score - ns) / T):
            score, cur = ns, new
            acc += 1
            if ns < best[0]:
                best = (ns, list(pts), new)
        else:
            pts[i] = old
        if (s + 1) % log_every == 0:
            hist.append((s + 1, round(score, 2), round(best[0], 2)))
            print('    步 %d: 当前 %.2f  最好 %.2f  (T=%.2f, 接受率 %.2f)' % (s + 1, score, best[0], T, acc / (s + 1)), flush=True)
    return best, hist


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    tool = Tool()
    rng = random.Random(seed)
    pts = []
    while len(pts) < 19:
        v = random_point(rng)
        if v not in pts:
            pts.append(v)
    t0 = time.time()
    res = tool.caps(pts)
    print('随机配置: 违规 %d / 超出 %d | 各维候选数 %s | 求值 %.0f ms' % (res[0], res[1], res[2], (time.time() - t0) * 1000))
    best, hist = anneal(tool, rng, steps)
    print('最好: 得分 %.2f 违规 %d / 超出 %d | 各维候选数 %s' % (best[0], best[2][0], best[2][1], best[2][2]))
    for p in best[1]:
        print(''.join(map(str, p)))
