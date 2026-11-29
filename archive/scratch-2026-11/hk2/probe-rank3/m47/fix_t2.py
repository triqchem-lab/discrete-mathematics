p = '/tmp/hk2/probe-rank3/m47/tree11.py'
s = open(p, encoding='utf-8').read()
a = "print('查询(规范化前约束数, 见证长)', [(len(q), len(s)) for q, s in zip(pr['queries'], pr['stores'])][:8])\n"
assert s.count(a) == 1
s = s.replace(a, "print('sizes 计数', dict(Counter(pr['sizes'])), ' popcount 计数', dict(Counter(bin(m).count('1') for m in pr['masks'])))\n")
a = "print('轨道 %d: 类型 %s, 界 %d, 约束行 %d, 零空间非零向量 %d (维 %d), 候选 %d, 记录叶子 %d, sizes %s' % (\n    idx0, o['kind'], o['rank_lower_bound'], len(o['rows9']), nv, round(__import__('math').log(nv + 1, 3)), len(minimal), len(pr['sizes']), pr['sizes']))\nprint('masks', [bin(m) for m in pr['masks']])\n"
assert s.count(a) == 1
s = s.replace(a, "print('轨道 %d: 类型 %s, 界 %d, 约束行 %d, 零空间非零向量 %d (维 %d), 候选 %d, 记录叶子 %d' % (\n    idx0, o['kind'], o['rank_lower_bound'], len(o['rows9']), nv, round(__import__('math').log(nv + 1, 3)), len(minimal), len(pr['sizes'])))\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
