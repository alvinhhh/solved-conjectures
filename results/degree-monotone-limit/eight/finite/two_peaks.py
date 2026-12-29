"""Finite arithmetic checks for the incidence and path estimates in PROOF.md."""
from itertools import combinations, product


def require(test, data):
    if not test:
        raise AssertionError(data)


def identities():
    # Coordinates are independent after solving for I, A, B, J and p.
    for i in range(11):
        P,H,N,T,D,E,leaf,b,r,R,z = (int(k==i) for k in range(11))
        B = R+H-P
        A = 2*B+D+E+leaf-4*H
        J = D-N
        p = 2*r+b
        twice_I = 3*N-2*T-D+E-p
        twice_defect = 2*(2*B+D+E-3*H-p-leaf)-twice_I
        X = twice_defect+6*P+3*leaf+b
        require(X==4*R+2*T+3*J-2*r+E+leaf-2*(H-P), i)
        require(z-(4*P-X+A+2*R+J)==z+J+2*T-2*r-N, i)
    print("Linear counts checked on 11 basis vectors")


def cubic_paths():
    tested = 0
    for m in range(2,7):
        for left,right in product((0,1),repeat=2):  # isolated low at this end
            h = [2-left]+[1]*(m-2)+[2-right]
            c = 2*(m-1)+3*sum(x-1 for x in h)
            marks = 0
            for i,x in enumerate(h):
                prefix = max(i+1+left,m-i+right)
                if prefix >= 6:
                    continue
                if prefix == 5:
                    marks += 2*x
                elif x == 2:
                    marks += x
            require(c-marks>=max(2,left+right),(m,left,right,c,marks))
            tested += 1
    print("Nonrow cubic path end patterns checked",tested)


def equal_components():
    tested = 0
    for m in (3,4):
        edges = list(combinations(range(m),2))
        for chosen in product((0,1),repeat=len(edges)):
            adj = [set() for _ in range(m)]
            for (a,b),flag in zip(edges,chosen):
                if flag:
                    adj[a].add(b)
                    adj[b].add(a)
            def longest(v,used):
                return 1+max((longest(u,used|{u}) for u in adj[v]-used),default=0)
            seen = {0}
            for _ in range(m):
                seen |= set().union(*(adj[v] for v in seen))
            if len(seen)<m:
                continue
            lengths = [longest(i,{i}) for i in range(m)]
            for colors in product("WUP",repeat=m):
                if colors.count("P")>2:
                    continue
                tested += 1
                floor = int("U" in colors)
                for color,nb in zip(colors,adj):
                    d = len(nb)
                    floor += dict(W=2*d-2,U=d,P=2*d)[color]
                if floor>4:
                    continue
                if floor>=3:
                    require(any(t=="W" and lengths[i]+2<6
                                for i,t in enumerate(colors)),(adj,colors,floor))
                else:
                    # This sole shape needs the direct extension at its middle.
                    require(colors==("W",)*3 and sorted(map(len,adj))==[1,1,2],
                            (adj,colors,floor))
    print("Connected labelled degree-four components with peak cap checked",tested)


if __name__ == "__main__":
    identities()
    cubic_paths()
    equal_components()
    bounds = [2*(4-h)+h*(h-1)//2+int(h>0) for h in range(5)]
    require(min(bounds)>=6,bounds)
    print("Five-high-vertex path costs without W for 0 to 4 strict steps",bounds)
    for n,e in ((34,49),(40,58)):
        require(2*e==3*n-4,(n,e))
        print("Order",n,"excluded size",e,"lower bound",(3*n-2)//2)
