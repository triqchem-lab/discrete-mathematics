#!/usr/bin/env python3
"""跑前登记的期望读数（校准计划 §5）。生成器从这里取数发射对账子句; 模拟读数与这里不符就拒绝发射。

节点 / 叶 / 最深 / 扫描指数: 纯 Python 的分类审计读数（audit_types_d4.analyze, 2026-12-17, 精确值）,
  内核那一侧由检查件的 stats 对账子句复现（R8）。
墙钟: 预测区间, 在跑 Agda 之前写死; 依据只有轨道 35 手写件的一个点（搜索头求值 7.3 秒 / 扫描指数 448,441）。
"""
from __future__ import annotations

# ---- Python 读数（精确; 来自 audit-types-d4.tsv 与轨道 35 的自检行）----
EXPECTED = {
    35: dict(d=3, L=12, N=13, K=19, nodes=3789, leaves=2663, depth=11, scan=82576, scan_depth=448441),
    151: dict(d=4, L=12, N=40, K=47, nodes=636, leaves=1577, depth=9, scan=42069, scan_depth=201735),
    286: dict(d=4, L=13, N=40, K=64, nodes=14880, leaves=26595, depth=12, scan=1180594, scan_depth=6961087),
}

# ---- 墙钟预测（秒）与停止线: 2026-12-17 在校准计划里写死, 早于任何一次通用构造器的编译 ----
PREDICTED_WALL_S = {35: (25, 60), 151: (20, 80), 286: (130, 330)}
STOP_LINE = {35: (600, 6.0), 151: (300, 6.0), 286: (1200, 6.0)}      # (秒, GB): 过线即停、先截段

# ---- 修订记录（带时间与理由; 原预测保留在上面不改）----
# 2026-12-17 桥接回归（轨道 35, 同一份 19 条记录走通用构造器）: rc=0, 87.6 秒 / 峰值 2.33 GB, 落在预测区间 25–60 之外。
#   按计划「读数不落预测区间就先截段」处理, 见 probe_cost_split.py 与 README; 修订后的预测写在 README 的读数表里。
AMENDMENTS = [
    "2026-12-17 bridge-35: rc=0, 87.6 s / 2.33 GB, outside 25-60 s; cost-split before any 151/286 run",
]
