"""盘点: 候选目录里每个文件 (a) 是否已按相同内容在仓库里 (git blob 哈希), (b) 类型, (c) 大小。"""
import hashlib, os, subprocess, sys, json
REPO = '/Users/zesheng/work/discrete-mathematics'
out = subprocess.run(['git', '-C', REPO, 'ls-files', '-s', '-z'], capture_output=True, check=True).stdout
repo = {}
for ent in out.split(b'\0'):
    if not ent:
        continue
    meta, path = ent.split(b'\t', 1)
    sha = meta.split()[1].decode()
    repo.setdefault(sha, []).append(path.decode())
print('仓库已跟踪文件数:', sum(len(v) for v in repo.values()))
def blob_sha(p):
    h = hashlib.sha1()
    with open(p, 'rb') as f:
        h.update(b'blob %d\0' % os.path.getsize(p))
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()
SKIP_EXT = {'.agdai', '.pyc', '.o', '.dSYM', '.out'}
res = {}
for d in sys.argv[1:]:
    for root, _, files in os.walk(d):
        for f in sorted(files):
            p = os.path.join(root, f)
            ext = os.path.splitext(f)[1]
            if ext in SKIP_EXT or f == '.DS_Store':
                continue
            rel = os.path.relpath(p, '/private/tmp')
            if os.path.islink(p):
                res[rel] = {'symlink': os.readlink(p)}
                continue
            sz = os.path.getsize(p)
            sha = blob_sha(p)
            res[rel] = {'size': sz, 'in_repo': repo.get(sha, [])[:2], 'sha': sha}
json.dump(res, open('/tmp/hk2/move/inventory.json', 'w'), ensure_ascii=False, indent=0)
tot = sum(v.get('size', 0) for v in res.values()); n = len(res)
dup = sum(1 for v in res.values() if v.get('in_repo'))
dupsz = sum(v.get('size', 0) for v in res.values() if v.get('in_repo'))
print('候选文件 %d 个, %.1f MB; 其中内容已在仓库里 %d 个 (%.1f MB)' % (n, tot / 1e6, dup, dupsz / 1e6))
