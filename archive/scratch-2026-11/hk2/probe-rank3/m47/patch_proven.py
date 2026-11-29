p = '/Users/zesheng/work/discrete-mathematics/PROVEN.md'
add = open('/tmp/hk2/probe-rank3/m47/proven33.md', encoding='utf-8').read()
s = open(p, encoding='utf-8').read()
assert s.count('## 三十三、') == 0
assert add.count('__FULL_TESTS__') == 1
n0 = len(s.encode('utf-8'))
s2 = s + add
assert len(s2.encode('utf-8')) == n0 + len(add.encode('utf-8'))
open(p, 'w', encoding='utf-8').write(s2)
s3 = open(p, encoding='utf-8').read()
assert len(s3.encode('utf-8')) == n0 + len(add.encode('utf-8')) and s3.count('## 三十三、') == 1
print('PROVEN 追加后', len(s3.encode('utf-8')), '字节（原', n0, '）, 行数', s3.count('\n'))
