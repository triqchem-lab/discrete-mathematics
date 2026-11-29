# 用法: rep.py <文件> <序号>; 从 a<N>.txt / b<N>.txt 读旧串、新串, 断言旧串恰出现一次
import sys
p, n = sys.argv[1], sys.argv[2]
a = open('a%s.txt' % n, encoding='utf-8').read()
b = open('b%s.txt' % n, encoding='utf-8').read()
s = open(p, encoding='utf-8').read()
if s.count(a) != 1:
    print('旧串出现次数', s.count(a)); sys.exit(1)
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('替换完成', len(s.encode('utf-8')), '字节')
