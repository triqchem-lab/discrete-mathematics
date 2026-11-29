# 探针第五步（会话级）: 局部搜索第一阶段 —— 压小重量相关关系。
# 19 个首因子 = 9×19 矩阵的列。零空间码里重量 ≤ 8 的码字 = 「≤ 8 个点线性相关」。
# 目标: 重量 ≤ 7 的码字数 = 0（任意 7 个点无关）, 重量 8 的码字数尽量少。
# 走法: 按「参与的小重量码字数」挑要换的点, 试 K 个随机替换, 取最好的一步（允许持平的移动）。
import random
import sys
import time

sys.path.insert(0, '/tmp/hk2/probe')
import probe3 as P3


class Tool(P3.Tool):
    def girth(self, points):
        self.p.stdin.write('G %d %s\n' % (len(points), ' '.join(''.join(map(str, p)) for p in points)))
        self.p.stdin.flush()
        res = {}
        for _ in range(3):
            line = self.p.stdout.readline()
            if not line:
                raise RuntimeError('tool died')
            f = line.split()
            res[f[0]] = [int(x) for x in f[1:]]
        return res['G'][0], res['G'][1], res['GW'], res['GP']


def random_point(rng):
    while True:
        v = tuple(rng.randrange(3) for _ in range(9))
        if any(v):
            return v


def climb(tool, rng, K=8, max_steps=400, time_limit=120.0, log=None):
    pts = []
    seen = set()
    while len(pts) < 19:
        v = random_point(rng)
        if v not in seen:
            seen.add(v)
            pts.append(v)
    rank, pen, gw, gp = tool.girth(pts)
    t0 = time.time()
    steps = 0
    for step in range(max_steps):
        if time.time() - t0 > time_limit:
            break
        if sum(gp) == 0:
            break
        # 按 participation 挑点
        i = rng.choices(range(19), weights=[x + 1 for x in gp])[0]
        old = pts[i]
        best = None
        for _ in range(K):
            while True:
                v = random_point(rng)
                if v not in seen:
                    break
            pts[i] = v
            r2, p2, gw2, gp2 = tool.girth(pts)
            if best is None or p2 < best[0]:
                best = (p2, v, gw2, gp2, r2)
            pts[i] = old
        if best[0] <= pen:
            pts[i] = best[1]
            seen.discard(old)
            seen.add(best[1])
            pen, gw, gp, rank = best[0], best[2], best[3], best[4]
            steps += 1
        else:
            # 这个点换不动: 换别的点（把它的权重临时记零）
            gp = list(gp)
            gp[i] = 0
            if sum(gp) == 0:
                break
    return pts, rank, pen, gw, steps


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    restarts = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    K = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    tool = Tool()
    rng = random.Random(seed)
    best = None
    for it in range(restarts):
        t0 = time.time()
        pts, rank, pen, gw, steps = climb(tool, rng, K=K, time_limit=150.0)
        print('[%d] 罚项 %d | 秩 %d | 步数 %d | %.1fs | 重量 1..9 的码字直线数: %s'
              % (it, pen, rank, steps, time.time() - t0, gw), flush=True)
        if best is None or pen < best[0]:
            best = (pen, pts, gw)
    print('最好: 罚项 %d | 码字直线数 %s' % (best[0], best[2]))
    print('配置:')
    for p in best[1]:
        print(''.join(map(str, p)))
