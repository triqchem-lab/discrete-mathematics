# 全枚举找具体例子：规范代表元个数（对账 576）、字典序第一个规范代表元、它乘 2、规范但不全可逆的 N
import itertools
add=lambda a,b:(a+b)%3
mul=lambda a,b:(a*b)%3
def det(M):
    (a,b,c),(d,e,f),(g,h,i)=M
    return add(add(add(mul(a,mul(e,i)),mul(b,mul(f,g))),mul(c,mul(d,h))),
               neg(add(add(mul(c,mul(e,g)),mul(b,mul(d,i))),mul(a,mul(f,h)))))
neg=lambda a:(-a)%3
def lin(a,b,N):
    return tuple(tuple(add(mul(a,1 if r==c else 0),mul(b,N[r][c])) for c in range(3)) for r in range(3))
def C():
    for q,r,s,t,u,v,w,x in itertools.product(range(3),repeat=8):
        yield ((0,q,r),(s,t,u),(v,w,x))
def firstnz(N):
    flat=[N[0][1],N[0][2],N[1][0],N[1][1],N[1][2],N[2][0],N[2][1],N[2][2]]
    for v in flat:
        if v: return v
    return 0
nz=lambda a,b:(a,b)!=(0,0)
good=[];bad=None
for N in C():
    if firstnz(N)!=1: continue
    if all(det(lin(a,b,N)) for a in range(3) for b in range(3) if nz(a,b)): good.append(N)
    elif bad is None: bad=N
print('goodRep 个数 =',len(good),'（台账 576）')
g=good[0]
print('字典序第一个规范代表元 r =',g,' det(r) =',det(g))
r2=tuple(tuple(mul(2,x) for x in row) for row in g)
print('2r =',r2,' 首个非零分量 =',firstnz(r2))
print('规范但不全可逆的 N =',bad,' 奇异元 (a,b)：',[(a,b) for a in range(3) for b in range(3) if nz(a,b) and det(lin(a,b,bad))==0])
print('r 与 2r 张成同一平面：',set(lin(a,b,g) for a in range(3) for b in range(3))==set(lin(a,b,r2) for a in range(3) for b in range(3)))
# 一个 N11 ≠ 0 的 N，其 shrink 是 good[0]：N = r + I
N1=tuple(tuple(add(g[r][c],1 if r==c else 0) for c in range(3)) for r in range(3))
print('N = r + I =',N1,' det(I+N) 等平面全可逆：',all(det(lin(a,b,N1)) for a in range(3) for b in range(3) if nz(a,b)))
