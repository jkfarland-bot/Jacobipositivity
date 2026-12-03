from collections import Counter
p=67; k=8; q=[0]*p
for x in range(1,p): q[x*x%p]=1
A=range(1,4*k+2); prod=Counter(); src={}
def add(v,why):
    assert 1<=v<=4*k+1 and q[v], (v,why); prod[v]+=1; src.setdefault(v,[]).append(why)
for v in (1,4,2*k+1,3*k+1,4*k+1): add(v,'fixed')
for n in range(1,k+1):           # the paper's intervals run up to k-1/8
    r=2*n+1
    if q[r]:
        add(r,f'n={n} itself'); add((p-r)//2,f'n={n} (p-r)/2')
        if n<=k/2-3/8: add(4*r,f'n={n} 4r')
        if n>k-1/8 and n<=3*k/2: add(4*r-p,f'n={n} 4r-p')
    else:
        if n<k: add(2*r,f'n={n} 2r')
        if n<=k/4-7/16: add(8*r,f'n={n} 8r')
        if k/2-5/16<n<=3*k/4-1/4: add(8*r-p,f'n={n} 8r-p')
        if k/2-1/4<=n<k-1/8: add(p-4*r,f'n={n} p-4r')
print("produced with multiplicity:",sum(prod.values()),"distinct:",len(prod),"true #QR:",sum(q[1:4*k+2]))
for v,c in prod.items():
    if c>1: print(v,src[v])
