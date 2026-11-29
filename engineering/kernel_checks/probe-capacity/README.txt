probe-capacity —— F₃ ⟨3,3,3⟩「容量–剖面」探针的探索性脚本与日志（2026-11-28）
================================================================================
正式件在仓库里:
  engineering/wang_f3ext/standalone/orbit_lookup.cc      查表件（子空间 → 证书界; 完备的容量约束检查）
  engineering/wang_capacity_probe.py                     驱动: 容量表 + 四道验证（ALL_PASS）
  engineering/tests/test_wang_capacity_probe.py           8 项测试
  PROVEN §二十三                                           记录与结论
构建: bash engineering/wang_f3ext/build.sh 3 lookup /tmp/wang-f3/orbit_lookup
运行: ORBIT_LOOKUP=/tmp/wang-f3/orbit_lookup python3 engineering/wang_capacity_probe.py

这里的脚本是会话级探索（依赖 /tmp/hk2 路径与 probe 之间的相互 import, 原样保存, 不保证可直接重跑）:
  probe1_table.py / probe1.log     容量表（从 736 轨道证书重算）
  probe2.py / probe2.log           随机 d 维子空间的 L 分布; 随机 19 点配置的违规画像
  probe3.py / probe3c.log          验证: 自检 / 两套完备枚举互证 / Laderman r=23 零违规
  probe4.py / probe4.log           稀疏族（矩阵单位 + 二元和）: 219–533 处违规
  probe5.py / probe5_s*.log        「相关关系稀疏度」局部搜索: 罚项 996 → 900–936 后卡死
  probe6.py / probe6.log           秩 1 / 秩 2 法向量超平面内部的类型分布
  probe7.py / probe7.log           规范化族（12–16 个点在秩 1 法向量超平面里）: 685–1400 处违规
  probe8.py / probe8.log           ✗ 作废: 轨道大小数错, 配置只有 16 个点
  probe9.py / probe9*.log          类型无关放宽版 + 退火: 686 → 331–350 后冻住
  probe10.py / probe10.log         穷举: 过一条固定直线（秩 1 / 秩 2 / 可逆）的全部 3280 个平面的界
  probe11.py / probe11.log         穷举: 秩 1 法向量超平面 H₀ 内全部 7 维(3280)与 6 维(896260)子空间的界
  install_tool.py                  把会话版查表件换头注后写进仓库 standalone/orbit_lookup.cc
  commit-msg-probe.txt             提交说明（git commit -F）
  orbit_lookup_main.cc             查表件在收进仓库之前的会话版本（正文与仓库件逐字相同, 头注不同）

结论（见 PROVEN §二十三）: 没有找到 r = 19 下零违规且 Σ秩 ≥ 28 的首因子配置; 也没有证明它不存在。
