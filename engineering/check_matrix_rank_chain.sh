#!/usr/bin/env bash
# 矩阵乘法指数 / 秩下界线（PROVEN §十五–§四十，M13–M57）的逐模块独立编译闸门（2026-11-29）。
#
# 对标 check_rh_chain.sh 的纪律: 每个模块「删掉自己的接口再编译」+ exit=0 + 0 postulate / 0 洞 / 0 REWRITE。
# 另外比链脚本多查一项: 模块自身的警告。只有「弃用别名」一类（stdlib 的 UserWarning: … was deprecated）放行并照常打印条数;
# 其它自身警告算不通过。已知放行中的: M41 `TensorRankForced3GF3` 的 `≤-step`（60 条）——换成 `m≤n⇒m≤1+n` 即可消除,
# 但会让 15 个下游模块重编, 留给机器宽裕的时候做（2026-11-29）。
# 与全库门禁（check_all_modules_parallel.sh）的区别: 那个需要 math-proof preset 的 gates.mjs（不在仓库里）,
# 这里是自足的 bash, 只覆盖本线自己的模块（LinearAlgebra 下的 TensorRank* / Matrix3* / StrassenGF3 / ListBounds / Matrix12*
# 与 RingTheory/TritStdlibRing）, 依赖走缓存。
#
# 用法:
#   ./engineering/check_matrix_rank_chain.sh                       # 全部
#   ./engineering/check_matrix_rank_chain.sh TensorRankGF3        # 只跑一个（模块名, 不带 .agda）
#   MR_AGDA=agda ./engineering/check_matrix_rank_chain.sh         # 指定 agda
#   RECHECK=0 ./engineering/check_matrix_rank_chain.sh            # 不删接口（只吃缓存, 几秒; Agda 对未变的模块静默跳过）
#   MR_LOGS=/某目录 ./engineering/check_matrix_rank_chain.sh      # 保留每个模块的编译日志（缺省删除）
# 退出码: 0 = 全绿; 1 = 有模块编译失败, 或自身有弃用别名以外的警告; 2 = 有 postulate / 洞 / REWRITE; 42 = 模块文件缺失。
#
# 一次只编一个: 重条目分册单个峰值 4–4.5 GB（PROVEN §三十九）。不要与别的 Agda 编译并行。
set -u
cd "$(dirname "$0")/.." || exit 2      # 仓库根
AGDA="${MR_AGDA:-${AGDA:-agda}}"
BUILD="${BUILD:-_build}"
DIR="src/Sovereign/Algebra/LinearAlgebra"
RECHECK="${RECHECK:-1}"
LOGDIR="${MR_LOGS:-}"
command -v "$AGDA" > /dev/null 2>&1 || { echo "找不到 Agda: ${AGDA}（用 MR_AGDA=<路径> 指定）" >&2; exit 2; }
[ -d "$DIR" ] || { echo "找不到 ${DIR}（要在仓库里运行）" >&2; exit 2; }

# 模块清单按名字现取（增删模块不用改脚本）
MODS=$( (cd "$DIR" && ls TensorRank*.agda Matrix3*.agda StrassenGF3.agda ListBounds.agda Matrix12*.agda) | sed 's/\.agda$//' )
MODS="$MODS
$(find src/Sovereign/Algebra/RingTheory -maxdepth 1 -name 'TritStdlibRing.agda' | sed 's#.*/##; s/\.agda$//')"
n_mods=$(echo "$MODS" | rg -c . 2>/dev/null || echo "$MODS" | grep -c .)
only="${1:-}"
[ -n "$LOGDIR" ] && mkdir -p "$LOGDIR"

echo "=== 矩阵乘法指数 / 秩下界线 逐模块独立编译 ==="
echo "agda: ${AGDA}   模块数: ${n_mods}   删接口重编: ${RECHECK}"
echo ""

# 剥离注释后扫描（避免注释里的字样误报）
strip_comments() {
  sed -e 's/{-[^}]*[^}]*}-//g' -e 's/--.*$//' "$1"
}
own_warnings() {   # 模块自身的警告 / 错误: 总数 与 其中「弃用别名」类的条数
  python3 -I -c '
import re, sys
s = open(sys.argv[1], encoding="utf-8", errors="replace").read()
hits = list(re.finditer(re.escape(sys.argv[2]) + r"\.agda:\d[\d.-]*: (warning|error)", s))
dep = 0
for i, m in enumerate(hits):
    chunk = s[m.start():(hits[i + 1].start() if i + 1 < len(hits) else m.start() + 400)]
    if m.group(1) == "warning" and "was deprecated" in chunk:
        dep += 1
print(len(hits), dep)
' "$1" "$2"
}

fail_compile=0
fail_post=0
done_n=0
start_all=$(date +%s)
for m in $MODS; do
  if [ -n "$only" ] && [ "$m" != "$only" ]; then continue; fi
  if [ -f "$DIR/$m.agda" ]; then f="$DIR/$m.agda"; else f=$(find src/Sovereign -name "$m.agda" -not -path "*/archive/*" | head -1); fi
  if [ -z "$f" ] || [ ! -f "$f" ]; then echo "❌ ${m}: 模块文件未找到"; fail_compile=1; continue; fi
  if [ "$RECHECK" != "0" ]; then rm -f "$BUILD"/*/agda/"${f%.agda}".agdai; fi
  log="${LOGDIR:-/tmp}/mr_chain_$$_${m}.log"
  t0=$(date +%s)
  if "$AGDA" "$f" > "$log" 2>&1; then rc=0; else rc=$?; fi
  secs=$(( $(date +%s) - t0 ))
  read own dep <<EOF
$(own_warnings "$log" "$m")
EOF
  if [ "$rc" -eq 0 ] && [ "$own" = "$dep" ]; then
    if [ "$own" = "0" ]; then echo "✅ ${m}: exit=0  自身警告/错误=0  ${secs}s"
    else echo "✅ ${m}: exit=0  自身警告 ${own} 条（全是弃用别名, 见下）  ${secs}s"; fi
  else
    echo "❌ ${m}: exit=${rc}  自身警告/错误=${own}（其中弃用别名 ${dep}）  ${secs}s  日志 ${log}"
    fail_compile=1
  fi
  body="$(strip_comments "$f")"
  post=$(echo "$body" | grep -cE '^\s*postulate\b|\bpostulate\s+[A-Za-z_(]' || true)
  hole=$(echo "$body" | grep -c '{!' || true)
  rw=$(echo "$body" | grep -c '{-#\s*REWRITE' || true)
  if [ "$post" -gt 0 ] || [ "$hole" -gt 0 ] || [ "$rw" -gt 0 ]; then
    echo "  ⚠️  ${m}: postulate=${post} hole=${hole} REWRITE=${rw}"
    fail_post=1
  fi
  [ -z "$LOGDIR" ] && [ "$rc" -eq 0 ] && [ "$own" = "$dep" ] && rm -f "$log"
  done_n=$((done_n + 1))
done
echo ""
echo "编了 ${done_n} 个, 合计 $(( $(date +%s) - start_all )) 秒"
if [ "$fail_compile" -eq 0 ] && [ "$fail_post" -eq 0 ]; then
  echo "✅ 整线健康: 全部 exit=0、自身无警告（或只有弃用别名）, 零 postulate / hole / REWRITE"
  echo "ALL_PASS"
  exit 0
elif [ "$fail_compile" -ne 0 ]; then
  echo "❌ 存在编译失败, 或自身有弃用别名以外的警告"
  exit 1
else
  echo "❌ 存在 postulate / hole / REWRITE 泄漏"
  exit 2
fi
