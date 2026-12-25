"""Small integer certificate for an explicit family of denominator witnesses.

Coordinates in the template are residues modulo D. The checks below examine the
entire set of center pairs and unordered low-center triples, with repetitions.
"""
from itertools import combinations_with_replacement as multisets

D = 24 * 20000
f = D // 2


def require(ok, *data):
    if not ok:
        raise ValueError(*data)


def least(x, q=D):
    return abs((x + q//2) % q - q//2)


def templates(p, copies, switches):
    # A switch is specified by its starting site and the chosen lift, 0 or 1.
    low = {"V": 7*D//8}
    allowed = set()
    for i, t in enumerate(copies):
        low[f"P{i}"] = (p+i*(D//6))%D
        low[f"R{i}"] = (f-2*p-i*(D//6))%D
        low[f"X{i}"] = t
        low[f"Y{i}"] = (f-p-i*(D//6)-t)%D
        allowed.add(tuple(sorted((f"P{i}",f"X{i}",f"Y{i}"))))
        for j in range(i+1):
            allowed.add(tuple(sorted((f"P{i}",f"P{j}",f"R{(i+j)%6}"))))
    for i,(u,branch) in enumerate(switches):
        require((f-u+branch*D)%2 == 0)
        low[f"U{i}"] = u
        low[f"Z{i}"] = ((f-u+branch*D)//2)%D
        allowed.add(tuple(sorted((f"U{i}",f"Z{i}",f"Z{i}"))))
    centers = dict(low)
    centers["O"] = 0
    centers.update({"~"+name:(f-x)%D for name,x in centers.copy().items()})
    centers.update(L=D//4, H=3*D//4)
    return centers,low,allowed


def verify(template):
    centers,low,allowed = templates(*template)
    order = sorted(centers,key=centers.get)
    gaps = [((centers[b]-centers[a])%D,a,b) for a,b in zip(order,order[1:]+order[:1])]
    require(min(gaps)[0]>0,min(gaps))
    triples = set()
    margin = D
    for i,j,k in multisets(sorted(low),3):
        offset = least(low[i]+low[j]+low[k]-f)
        if offset == 0:
            triples.add((i,j,k))
        else:
            margin = min(margin,offset)
    require(triples == allowed,triples ^ allowed)
    standard = templates(template[0],template[1],[])[0]
    base = sorted(standard,key=standard.get)
    tags = [(a,b) for a,b in zip(base,base[1:]+base[:1])]
    half = [(a,b) for a,b in tags if ((standard[a]-D//4)%D)<D//2]
    require(len(half)==len(tags)//2)
    require(len(template[2]) == len(half))
    for i,(a,b) in enumerate(half):
        require(standard[a] < centers[f"U{i}"] < standard[b],a,b)
    return len(centers),len(triples),min(gaps)[0],margin


TEMPLATE = (442720, [201979, 397386, 466744, 220500, 21225, 135746], [(122096, 1), (126038, 1), (134442, 1), (142904, 0), (159178, 0), (164796, 1), (195252, 0), (199822, 0), (202054, 1), (210456, 0), (219500, 1), (221148, 0), (230588, 1), (238188, 1), (240512, 0), (246206, 1), (276530, 0), (279788, 1), (281260, 0), (294686, 1), (299664, 0), (300784, 0), (307854, 0), (321140, 1), (322988, 0), (335928, 1), (357728, 1)])


def interior(n):
    """Exact minima and additive witnesses. Values returned in units of 1/M."""
    m=1<<(n+6)
    word={i:(0 if i<0 else m if i>6*n else (2,3,4,5,6,3)[i%6]<<(i//6))
          for i in range(-12,6*n+7)}
    h={}
    for i,a in word.items():
        for j,c in word.items():
            h[i+j]=min(h.get(i+j,2*m+1),a+c)
    require(len(h)==12*n+37)
    for s in range(-24,12*n+7):
        require(any(s-i in word and i+6 in word and word[i]+word[s-i]==h[s]
                    and word[i+6]+word[s-i]==h[s+6] for i in word),n,s)
    for l in range(1,n):
        scale=1<<l
        require([2*h[12*l+s] for s in range(12)]==
                [scale*j for j in [8,10,11,12,9,10,12,14,16,18,12,14]],n,l)
        for delta,offsets in [(1,(0,-4)),(6,(1,0)),(7,(2,1)),(8,(3,2)),(9,(4,3,-2))]:
            for r in offsets:
                i,j=6*l+r,6*l+delta-r
                if delta==9 and r==-2 and l==n-1:  # The second tie needs a complete following block.
                    continue
                require(word[i]+word[j]==h[i+j],i,j)
    bands={}
    for r in range(6):
        indices=[i for i in word if i%6==r]
        vals=[word[i] for i in indices]
        inc=[b-a for a,b in zip(vals,vals[1:])]
        require(inc==sorted(inc))
        bands[f"P{r}"]=bands[f"X{r}"]=(indices[0]//6,indices[-1]//6,20,21)
        sums=[s for s in h if s%6==r]
        require(h[min(sums)]==0 and h[max(sums)]==2*m)
        bands[f"R{r}"]=(min(sums)//6,max(sums)//6,20,18)
        bands[f"Y{r}"]=(2*(indices[0]//6),2*(indices[-1]//6),20,18)
    return bands


def verify_grid(n,q,bands):
    p0,x0,uv=TEMPLATE
    centers,low,allowed=templates(*TEMPLATE)
    def scale(t):
        return (t*q+D//2)//D
    target=2*((q+2)//4)
    if q%2:
        residue=(q+3)%4
        target=residue+4*((q-2*residue+4)//8)
    require(target%2==0 and abs(2*target-q)<=4)
    w=q//6+2
    b=6*w-q
    require(7<=b<=12)
    p=scale(p0)
    # Store inclusive interval [a,b], left and right heights, without the long gaps.
    fixed={"O":(-30,30,30,30), "~O":(target-30,target+30,30,30)}
    def add(name,a,b,l,r):
        a0=a%q
        b0=a0+b-a
        fixed[name]=(a0,b0,l,r)
        c=(target-b0)%q
        fixed["~"+name]=(c,c+b0-a0,60-r,60-l)
    for i,x in enumerate(x0):
        sites=(p+i*w,target-2*p-i*w,scale(x),target-p-i*w-scale(x))
        for j,tag in enumerate("PRXY"):
            name=tag+str(i)
            left,right,first,last=bands[name]
            if j%2:
                add(name,sites[j]-right*b,sites[j]-left*b,last,first)
            else:
                add(name,sites[j]+left*b,sites[j]+right*b,first,last)
    z=target//2
    fixed["L"]=(z,z,30,30)
    y=(target+q)//2
    if q%2:
        fixed["H"]=(y-1,y+2,29,31)
        require((target-q-3)%4==0)
        v=(target-q-3)//4
        add("V",v,v+1,15,15)
        require((target-y-2*v)%q==2)
    else:
        fixed["H"]=(y,y,30,30)
        v=scale(7*D//8)
        add("V",v,v,30,30)
    half=sorted((a,k) for k,(a,c,_,_) in fixed.items() if z<=a<=y)
    require(len(half)==len(uv)+1)
    def phase(t,end):
        return (t[2+end]-t[end])%2
    flips=[]
    for (_,i),(_,j) in zip(half,half[1:]):
        flips.append(phase(fixed[i],1)^phase(fixed[j],0))
    def required(t):
        # Map to the representative semicircle, where orientation is increasing.
        own=t
        if not z<t<y:
            t=(target-t)%q
        require(z<t<y)
        i=max(i for i,(_,k) in enumerate(half) if fixed[k][1]<t)
        phase0=phase(fixed[half[i][1]],1)
        return phase0 ^ ((own-t)%2) ^ (flips[i] if t>scale(uv[i][0]) else 0)
    for i,(u0,branch) in enumerate(uv):
        u=scale(u0)
        u+=(u-phase(fixed[half[i][1]],1))%2
        k=2+(target-u+branch*q)%2
        z0=(target-u-k+branch*q)//2%q
        if z0%2!=required(z0):
            u+=2
            z0=(z0-1)%q
        a=1 if flips[i] else 2
        add("U"+str(i),u,u+a,20,20)
        add("Z"+str(i),z0,z0+2,20,20)
        require((target-u-2*z0)%q==k)
        # Each projected unit edge lies in some unit triangle of equality.
        sizes=(a,2,2)
        for t,wid in enumerate(sizes):
            for edge in range(wid):
                require(any(k-edge-j-l in (1,2)
                            for j in range(sizes[(t+1)%3]) for l in range(sizes[(t+2)%3])))
    require(set(centers)==set(fixed))
    order=sorted(fixed,key=lambda key:fixed[key][0])
    require(order==sorted(centers,key=centers.get))
    for i,j in zip(order,order[1:]+order[:1]):
        left,right=fixed[i],fixed[j]
        dist=(right[0]-left[1])%q
        require(dist>200 and (dist+left[3]-right[2])%2==0,i,j,dist,q)
        require(all(least(x*D-centers[i]*q,q*D)<=32*n*D for x in left[:2]),i)
    # All unintended low triples must be separated even after adding 60 at each end.
    for i,j,k in multisets(sorted(low),3):
        a0=sum(fixed[t][0] for t in (i,j,k))
        a1=sum(fixed[t][1] for t in (i,j,k))
        s=(target-a0+180)%q-180
        if (i,j,k) in allowed:
            require(0<=s<=a1-a0,i,j,k)
        else:
            require(s>a1-a0+180,i,j,k)
    return sum(flips)


def run():
    print("centers, equalities, separation, slack",verify(TEMPLATE))
    grids=repairs=0
    for n in [8,9,10,13,24,65]:
        bands=interior(n)
        for r in range(12):
            q=64*D*n+r
            repairs+=verify_grid(n,q,bands)
            grids+=1
    print("grids",grids,"switch pairs",repairs,"length-two pairs",27*grids-repairs)


if __name__=="__main__":
    run()
