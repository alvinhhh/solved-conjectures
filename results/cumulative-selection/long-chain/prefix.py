"""A 13-deadline obstruction for the 5/3 comparison test."""
W = (1,3,6,13,20,29,41,58,82,117,165,231,325)
Q = (1,2,4,7,10,14,20,28,40,56,79,111,156)
Y = (624999,230000,105833,23925,7892,3613,1945,933,483,213,101,45,18)

def H(x):
    return x*(x+1)//2 if x>0 else 0

def contribution(i,h):
    value = 3*Y[i]*H(h)
    for j,t in enumerate(Y):
        lo = Q[i-1]-(j==i-1) if i else 0
        hi = Q[i]-(j==i)
        k = min(W[j],h)
        value -= 5*t*(H(k-lo)-H(k-hi))
    return value

def maximum():
    # The first row of a nonempty layer has length one.
    prev = [None,contribution(0,1)]
    for i in range(1,len(Y)):
        suffix = prev[:]
        for h in reversed(range(len(prev)-1)):
            suffix[h] = suffix[h+1] if prev[h] is None else max(prev[h],suffix[h+1])
        prev = [contribution(i,h)+suffix[min(h,W[i-1])] for h in range(W[i]+1)]
    return max(prev)

def reverse():
    # Independently count the occupied slots column by column.
    nxt = None
    for i in reversed(range(len(Y))):
        vals = [0]
        for t in range(1,W[i]+1):
            x = 3*Y[i]*t
            for j,wt in enumerate(Y):
                if W[j]<t:
                    continue
                lo = Q[i-1]-(j==i-1) if i else 0
                hi = Q[i]-(j==i)
                x -= 5*wt*max(0,min(t,hi)-lo)
            vals.append(vals[-1]+x)
        if nxt is not None:
            best = nxt[0]
            for h in range(W[i]):
                best = max(best,nxt[h])
                vals[h] += best
            vals[-1] += max(nxt)
        nxt = vals
    return nxt[1]

if __name__=='__main__':
    if not (sum(Y)==10**6 and min(Y)>0):
        raise AssertionError('prefix.py failed at check 52')
    if not (maximum()==reverse()==-8):
        raise AssertionError('prefix.py failed at check 53')
    print('Maximum weighted comparison on a nonempty layer: -8')
