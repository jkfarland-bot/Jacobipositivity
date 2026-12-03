p=43; q=[0]*p
for x in range(1,p): q[x*x%p]=1
chi=[0]+[1 if q[x] else -1 for x in range(1,p)]
H={1}; fr=[1]
while fr:
    y=fr.pop()
    for g in (p-1,2):
        z=y*g%p
        if z not in H: H.add(z); fr.append(z)
cos=[];seen=set()
for c in range(1,p):
    if c not in seen:
        C=sorted(c*h%p for h in H); seen|=set(C); cos.append(C)
f=[0]*p
for i,C in enumerate(cos):
    T=sum(chi[x] for x in C if x<p/2)
    e=1 if i==0 else (-1 if T>0 else 1)
    print("coset",C[:6],"... half-sum of chi:",T,"sign used:",e)
    for x in C: f[x]=e*chi[x]
assert all(f[(p-x)%p]==-f[x] and f[2*x%p]==-f[x] for x in range(1,p))
print("chi half-sum",sum(chi[1:22]),"  f half-sum",sum(f[1:22]))
print("f negative on:",[x for x in range(1,22) if f[x]<0])
