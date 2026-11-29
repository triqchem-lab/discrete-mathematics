probe-ft7 —— F-T7 的前置分析（2026-11-28; 会话级, 原样保存, 不保证可重跑; 不进仓库）

e_bound.cc        零依赖 C++: 对证书 736 个轨道逐个算初等机制的可达界 E(V) = max_{U ⊆ V} (dim U + 3·minrank(U) − 1)。
                  编译: clang++ -O2 -std=c++17 -o e_bound e_bound.cc
                  用法: ./e_bound orbits.txt [起始轨道 结束轨道] > out_all.txt   （全空间那一轨道要跑十几分钟以上）
                  输出列: idx codim bound dim n1 n2 n3 d2 d3 E mr
                  自检: 秩分布 1/338/8112/11232; 每个轨道的元素个数 = 3^dim、互不相同、含 0。
                  ⚠ 首版有 bug: 系数里的数字 0 被当成 2 倍, 元素集是错的, 搜索没往深处走（0.5 秒「跑完」）, 那一版的 E 表整体作废。
export_orbits.py  从证书导出 736 个轨道 → orbits.txt（每个轨道: 余维、证书界、V = W^⊥ 的一组基）。
dp_techniques.py  走查表件做「一次只消一项」的松弛递归, 分离叶子技术的贡献（A 全部叶子 / B 只用 flatten / C flatten+forced）。
                  需要 ORBIT_LOOKUP 指向 orbit_lookup 二进制。约 3 分钟。
                  自检: 每次查表返回轨道的界 = 证书界, 且余维 = 父节点余维 + 1。
                  ⚠ 首版把查表方向弄反（喂了 V 的基而不是 W 的基）, 当时的自检拿证书界比证书界, 恒真。
out_all.txt       e_bound 的输出。agg_all.txt 汇总。dp.log 是 dp_techniques 的输出。
.TXT
ls -la $A | awk '{print $5, $9}' | tail -12; echo "存档 out_all 行数: $(wc -l < $A/out_all.txt)"
__zcode_status=$?
if [ "$__zcode_status" -eq 0 ]; then pwd -P > '/var/folders/1y/m_v5fp856dv8wd6kkhb334d40000gn/T/zcode-8403c795-413d-4cb2-aba4-47eb7962bfa4-cwd'; fi
exit "$__zcode_status"