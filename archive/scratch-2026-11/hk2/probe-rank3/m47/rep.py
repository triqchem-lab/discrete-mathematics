# 用法: rep.py <文件> <旧串文件> <新串文件>; 断言旧串恰出现一次
import sys
p, a, b = sys.argv[1], open(sys.argv[2], encoding='utf-8').read(), open(sys.argv[3], encoding='utf-8').read()
s = open(p, encoding='utf-8').read()
if s.count(a) != 1:
    print('旧串出现次数', s.count(a)); sys.exit(1)
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('替换完成', len(s.encode('utf-8')), '字节')
