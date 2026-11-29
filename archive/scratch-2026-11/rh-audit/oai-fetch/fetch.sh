#!/bin/bash
# 用法: fetch.sh <清单> <目标根目录>   只下载, 不执行任何下载内容
PROXY=socks5h://127.0.0.1:10808
BASE=https://raw.githubusercontent.com/openai/math/main
LIST="$1"; DEST="$2"
n=0; f=0
while IFS= read -r p; do
  [ -z "$p" ] && continue
  out="$DEST/$p"
  if [ -s "$out" ]; then n=$((n+1)); continue; fi
  mkdir -p "$(dirname "$out")"
  if curl -sf --max-time 90 --proxy "$PROXY" -o "$out" "$BASE/$p" && [ -s "$out" ]; then
    n=$((n+1))
  else
    f=$((f+1)); echo "FAIL $p"; rm -f "$out"
  fi
done < "$LIST"
echo "FETCH_DONE ok=$n fail=$f list=$(wc -l < "$LIST" | tr -d ' ')"
