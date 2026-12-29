"""Finite convention checks for SEPARATION.md. No simulation of the gauge law."""
import sys
assert sys.flags.isolated and not sys.flags.optimize

def word(L, p, a):
    # Store links as (origin, axis, orientation), including wrapping.
    events = []
    for j,sign in ((0,1),(1,1),(0,-1),(1,-1)):
        for _ in range(a):
            q = list(p)
            q[j] = (q[j]+sign)%L
            q = tuple(q)
            events.append((p if sign==1 else q, j, sign))
            p = q
    return events

def mirror(L, events, j, parity):
    result = []
    for p,ax,sign in events:
        q=list(p)
        q[j]=(-q[j]-parity-int(j==ax))%L
        result.append((tuple(q),ax,-sign if ax==j else sign))
    return result

def contours():
    count=0
    for L in range(4,26,2):
        for j in (0,1):
            for parity in (0,1):
                for a in range(1,L//2+1):
                    for y in range(L):
                        corner=[L-1,L-1]
                        corner[j]=y
                        before=word(L,tuple(corner),a)
                        actual=mirror(L,before,j,parity)
                        corner[j]=(-y-parity-a)%L
                        target=word(L,tuple(corner),a)
                        inv=[(p,ax,-s) for p,ax,s in reversed(target)]
                        offset=inv.index(actual[0])
                        assert actual==inv[offset:]+inv[:offset]
                        count+=1
    return count

def strips():
    count=0
    for L in range(8,42,2):
        r=L//2-1
        for R in range(1,L//4):
            for a in range(0,r-2*R):
                for b in range(0,r-2*R):
                    for d in range(2*R,L-a-b-2*R-3):
                        x=max(R,d-(r-R-1-b))
                        y=d-x
                        assert R<=x<=r-R-1-a and R<=y<=r-R-1-b
                        for h in range(-R,R+1):
                            k=h//2
                            parity=h%2
                            assert 0<=x+k<=r-1-a and 0<=y+k<=r-1-b
                            assert (x+k)-(-(y+k)-b-parity)==d+b+h
                            assert R<=2*x+h<=L-R and R<=2*y+h<=L-R
                        count+=1
    return count

print("PASS",contours(),"oriented square words at both reflection parities")
print("PASS",strips(),"strip placements including unequal widths and the zero-width time case")
