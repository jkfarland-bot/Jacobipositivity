# Structural test: Zhang's argument only uses f(-x)=-f(x), f(2x)=(2/p)f(x), f(1)=1, f=+-1.
# Any f = eps_c * chi on cosets of H=<-1,2> satisfies these. Find p with min half-sum <= 0.
import sys
def primes(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
res=[]
for p in primes(20000):
    if p%4!=3 or p<7: continue
    chi=[0]*p
    for x in range(1,p): chi[x*x%p]=1
    chi=[1 if chi[x] else -1 for x in range(p)]
    # cosets of H
    H=set(); x=1
    gens=[p-1,2]; frontier=[1]; H={1}
    while frontier:
        y=frontier.pop()
        for g in gens:
            z=y*g%p
            if z not in H: H.add(z); frontier.append(z)
    idx=(p-1)//len(H)
    seen=set(); T=[]
    for c in range(1,p):
        if c in seen: continue
        coset={c*h%p for h in H}; seen|=coset
        T.append((c, sum(chi[x] for x in coset if x<p/2)))
    A=sum(chi[x] for x in range(1,(p+1)//2))
    worst=T[0][1]-sum(abs(t) for c,t in T[1:])
    res.append((p,idx,A,worst))
bad=[r for r in res if r[3]<=0]
print("primes p=3 mod 4, 7<=p<20000:",len(res))
print("index of <-1,2> >1:",sum(1 for r in res if r[1]>1))
print("pseudo-character with half-sum <=0 exists:",len(bad))
print("first 15:",bad[:15])
for p in (43,):
    print([r for r in res if r[0]==p])
