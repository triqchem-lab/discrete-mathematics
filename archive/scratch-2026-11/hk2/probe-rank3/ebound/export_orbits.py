#!/usr/bin/env python3
# 从证书导出 736 个轨道: 每个轨道给 W 的维数、证书界、以及 V = W^⊥ 的一组基（零化子）。
import os, sys
ROOT = '/Users/zesheng/work/discrete-mathematics'
sys.path.insert(0, os.path.join(ROOT, 'engineering'))
import wang_capacity_probe as P
orbits = P.load_orbits()
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'orbits.txt')
with open(out, 'w') as fh:
    fh.write('%d\n' % len(orbits))
    for o in orbits:
        basis = P.annihilator(o['rows'])
        assert len(basis) == 9 - o['codim'], (o['codim'], len(basis))
        fh.write('%d %d %d %d\n' % (o['index'], o['codim'], o['bound'], len(basis)))
        for v in basis:
            fh.write(''.join(map(str, v)) + '\n')
print('wrote', out, len(orbits), 'orbits; keys:', sorted(orbits[0].keys()))
from collections import Counter
print(Counter((o['codim'], o['bound']) for o in orbits))
