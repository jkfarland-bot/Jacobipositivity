from math import floor
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def chi_tab(p):
    q=[0]*p
    for x in range(1,p): q[x*x%p]=1
    return q
# Case 1: claimed lower bound vs true number of residues in {1..4k+1}
print("Case 1 (p=8k+3): primes where Zhang's claimed count exceeds the true number of QRs")
viol=[]
for p in range(11,200000,8):
    if not isprime(p): continue
    k=(p-3)//8
    F=5+2*floor((4*k-7)/16)+floor((4*k+2)/16)+3*floor(k/4)+2*floor((2*k+1)/8)
    q=chi_tab(p); true=sum(q[1:4*k+2])
    if F>true: viol.append((p,k,F,true))
print(len(viol), viol[:12])
# Case 2: literal construction, find double counts
print("Case 2 (p=8k+7): extra residue 2(8h+7) coincides with the pair representative 4k-2n'+2")
ex=[]
for p in range(31,3000,8):
    if not isprime(p): continue
    k=(p-7)//8; q=chi_tab(p)
    pairrep={}
    for n in range(k+1):
        a,b=4*n+3,4*k-2*n+2
        pairrep[n]= a if q[a] else b
        assert q[a]!=q[b]
    reps=set(pairrep.values())
    for h in range(0,k):
        n=2*h+1
        if 4*n+3>2*k+1: break
        if q[8*h+7] and 2*(8*h+7) in reps:
            ex.append((p,k,h,8*h+7,2*(8*h+7)))
            break
print(len(ex), ex[:8])
