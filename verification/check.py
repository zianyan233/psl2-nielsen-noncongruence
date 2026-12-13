"""Exact independent finite tests: signed Nielsen traces and projective generation.
No external packages. GF(p^d) uses a polynomial basis; all inverses are checked.
The computation is a cross-check, not the uniform proof.
"""
from itertools import product
from math import gcd, lcm
import json

class Field:
    def __init__(self, p, *lower):
        self.p = p
        d = len(lower) or 1
        q = self.q = p**d
        R = self.R = range(q)
        def enc(a):
            return sum((v % p) * p**i for i,v in enumerate(a))
        def dec(x):
            return [(x // p**i) % p for i in range(d)]
        self.n = [enc([-t for t in dec(i)]) for i in R]
        self.a = [[enc([u+v for u,v in zip(dec(i),dec(j))]) for j in R] for i in R]
        def mul(i,j):
            c = [0]*(2*d-1)
            for h,u in enumerate(dec(i)):
                for k,v in enumerate(dec(j)):
                    c[h+k] += u*v
            for k in range(2*d-2,d-1,-1):
                for h,v in enumerate(lower):
                    c[k-d+h] -= c[k]*v
            return enc(c[:d])
        self.m = [[mul(i,j) for j in R] for i in R]
        assert all(sorted(self.m[i]) == list(R) for i in range(1,q))

    def sign(self,t):
        x,y,z = t
        n = self.n
        return min(t,(n[x],y,n[z]),(x,n[y],n[z]),(n[x],n[y],z))

    def T(self,t):
        x,y,z = t
        return self.sign((x,z,self.a[self.m[x][z]][self.n[y]]))

    def U(self,t):
        x,y,z = t
        return self.sign((z,y,self.a[self.m[y][z]][self.n[x]]))

    def chi(self,t):
        a,m,n = self.a,self.m,self.n
        x,y,z = t
        return a[a[m[x][x]][m[y][y]]][a[m[z][z]][n[m[m[x][y]][z]]]]

    def exceptional(self,t):
        if self.chi(t)==4 % self.p or t.count(0)>=2:
            return True
        return t.count(0)==1 and all(self.m[b][b]==1 for b in t if b)

    def traces(self):
        left = {self.sign(t) for t in product(self.R,repeat=3)}
        stats = dict(triples=len(left),orbits=0,regular=0,full=0)
        excluded = set()
        while left:
            seed = min(left)
            orbit = {seed}
            stack = [seed]
            while stack:
                t = stack.pop()
                for w in self.T(t),self.U(t):
                    if w not in orbit:
                        assert w in left
                        assert self.chi(w)==self.chi(seed)
                        stack.append(w)
                        orbit.add(w)
            left.difference_update(orbit)
            stats["orbits"]+=1
            todo = set(orbit)
            widths = []
            while todo:
                w = t = todo.pop()
                d = 1
                while (w:=self.T(w)) != t:
                    todo.remove(w)
                    d+=1
                widths.append(d)
            full = max(widths)==lcm(*widths)
            if full:
                assert any(self.exceptional(w) for w in orbit), (self.q,seed,widths)
                excluded.update(orbit)
            stats["full"]+=full
            stats["regular"]+=not any(self.exceptional(w) for w in orbit)
        return stats,excluded

    def psl(self,excluded):
        m,a,n,R = self.m,self.a,self.n,self.R
        def rep(w):
            return min(w,tuple(n[z] for z in w))
        group = sorted({rep((x,y,z,t)) for x,y,z,t in product(R,repeat=4)
                        if a[m[x][t]][n[m[y][z]]]==1})
        N = len(group)
        assert N==self.q*(self.q*self.q-1)//gcd(2,self.q-1)
        ind = {g:i for i,g in enumerate(group)}
        ind.update({tuple(n[z] for z in g):i for i,g in enumerate(group)})
        one = ind[1,0,0,1]
        inverse = [ind[t,n[y],n[z],x] for x,y,z,t in group]
        trace = [a[x][t] for x,y,z,t in group]
        def prod(i,j):
            x,y,z,t = group[i]
            h,k,r,s = group[j]
            return ind[a[m[x][h]][m[y][r]],a[m[x][k]][m[y][s]],
                a[m[z][h]][m[t][r]],a[m[z][k]][m[t][s]]]
        def conj(i,j):
            return prod(prod(i,j),inverse[i])
        # Use the unprojectivized product's trace to keep the signs coupled.
        def XX(i,j):
            x,y,z,t = group[i]
            h,k,r,s = group[j]
            return a[a[m[x][h]][m[y][r]]][a[m[z][k]][m[t][s]]]
        def gen(i,j):
            seen = {one}
            todo = [one]
            while todo:
                g = todo.pop()
                for w in prod(g,i),prod(g,j):
                    if w not in seen:
                        seen.add(w)
                        todo.append(w)
            return len(seen)==N
        remaining = set(range(N))
        count = total = pairs = 0
        marks = set()
        inner = {}
        generators = []
        while remaining:
            x = min(remaining)
            cx = [conj(g,x) for g in range(N)]
            remaining.difference_update(cx)
            c = [g for g in range(N) if cx[g]==x]
            assert len(c)*len(set(cx))==N
            ys = set(range(N))
            while ys:
                y = min(ys)
                orbit = {conj(g,y) for g in c}
                ys.difference_update(orbit)
                freq = len(set(cx))*len(orbit)
                total += freq
                if gen(x,y):
                    assert freq==N
                    # Enumerate the entire simultaneous inner conjugacy class.
                    # The group is centerless even for q=2,3, so no duplicates.
                    for g in range(N):
                        k = (cx[g],conj(g,y))
                        assert k not in inner
                        inner[k] = count
                    generators.append((x,y))
                    pairs += freq
                    count += 1
                    t = self.sign((trace[x],trace[y],XX(x,y)))
                    marks.add(t)
                    assert (t in excluded)==(self.q<4), (self.q,x,y,t)
                    if self.q>=4:
                        assert not self.exceptional(t)
        assert total==N*N
        assert {self.T(t) for t in marks}==marks=={self.U(t) for t in marks}
        assert count*N==pairs==len(inner)
        # Independently act on *inner-conjugacy classes* of actual generating
        # pairs, without using traces to enumerate a single edge.
        first = [inner[x,prod(x,y)] for x,y in generators]
        second = [inner[prod(x,y),y] for x,y in generators]
        assert set(first)==set(second)==set(range(count))
        # Cross-check equivariance as a separate test.
        def label(i):
            x,y = generators[i]
            return self.sign((trace[x],trace[y],XX(x,y)))
        for i in range(count):
            assert self.T(label(i))==label(first[i])
            assert self.U(label(i))==label(second[i])
        left = set(range(count))
        components = []
        while left:
            seed = min(left)
            seen = {seed}
            todo = [seed]
            while todo:
                i = todo.pop()
                for j in first[i],second[i]:
                    if j not in seen:
                        assert j in left
                        seen.add(j)
                        todo.append(j)
            left.difference_update(seen)
            widths = []
            todo = set(seen)
            while todo:
                x = todo.pop()
                y = first[x]
                k = 1
                while y!=x:
                    todo.remove(y)
                    y = first[y]
                    k+=1
                widths.append(k)
            components.append((len(seen),sorted(widths)))
        components.sort()
        # Chen, arXiv:1510.05687, Appendix B.2, Table 5.  Record each
        # degree with multiplicity.  These are geometric inner components,
        # not absolute components or the trace quotient's orbits.
        published = {
            4:[10,10,18], 5:[10,10,18], 7:[7,7,32,32,36],
            8:[54]*4+[70]*3, 9:[15]*4+[20]*2+[24]*2+[32]*2,
            11:[22,22,30,30,36,64,72,72,80,80]
        }
        if self.q in published:
            assert [size for size,_ in components]==published[self.q]
        if self.q in (2,3):
            # Directly check the small cases are congruence.  Propagate a
            # label (x,y) under the natural row action over the prime field.
            # A bijective intertwiner proves the entire permutation action
            # depends only on the homology matrix modulo q.
            found = False
            for r,s in product(R,repeat=2):
                if r==s==0: continue
                label_small = {0:(r,s)}
                todo = [0]
                consistent = True
                while todo:
                    i = todo.pop()
                    x,y = label_small[i]
                    for j,z in ((first[i],(x,a[x][y])),(second[i],(a[x][y],y))):
                        if j not in label_small:
                            label_small[j] = z
                            todo.append(j)
                        if label_small[j]!=z:
                            consistent = False
                if consistent and len(set(label_small.values()))==count==self.q**2-1:
                    found = True
                    break
            assert found
        assert sum(size for size,_ in components)==count
        return dict(order=N,all_pairs=total,generating_pairs=pairs,inner_classes=count,signed_triples=len(marks),
                    inner_components=components)

def main():
    tests = [(2,), (3,), (2,1,1), (5,), (7,), (2,1,1,0), (3,1,0), (11,), (13,),
             (2,1,1,0,0), (17,), (19,), (23,), (5,2,0), (3,1,2,0), (29,), (31,),
             (2,1,0,1,0,0), (37,), (41,), (43,), (47,), (7,1,0)]
    out = []
    for params in tests:
        F=Field(*params)
        ts,excluded = F.traces()
        row = dict(q=F.q, trace_test=ts)
        if F.q<=11:
            row["psl_test"] = F.psl(excluded)
        out.append(row)
    print(json.dumps(out,sort_keys=True,indent=2))

if __name__=='__main__':
    main()
