"""Exhaustive verification on C6 and Chein's M(S3,2); Python 3, no dependencies."""
from itertools import permutations, combinations, product
from collections import Counter

def chein():
    g=list(permutations(range(3))); e=(0,1,2)
    def mul(a,b): return tuple(a[b[i]] for i in range(3))
    def inv(a): return tuple(a.index(i) for i in range(3))
    labels=list(product(range(2),g))
    def op(x,y):
        i,a=x; j,b=y
        c={(0,0):lambda:mul(a,b),(0,1):lambda:mul(b,a),
           (1,0):lambda:mul(a,inv(b)),(1,1):lambda:mul(inv(b),a)}[i,j]()
        return labels.index((i^j,c))
    assert labels[0]==(0,e)
    return [[op(a,b) for b in labels] for a in labels]

def subsets(n):
    for k in range(1,n+1):
        for a in combinations(range(n),k): yield frozenset(a)

def orbit(T,A,b):
    seen={b}; todo=[b]
    while todo:
        v=todo.pop()
        for a in A:
            w=T[a][v]
            if w not in seen: seen.add(w); todo.append(w)
    return frozenset(seen)

def check(T):
    n=len(T); X=set(range(n)); SS=list(subsets(n));
    assert all(set(r)==X for r in T)
    assert all({T[x][y] for x in X}==X for y in X)
    assert all(T[0][x]==T[x][0]==x for x in X)
    assert all(T[T[x][y]][T[z][x]]==T[x][T[T[y][z]][x]] for x,y,z in product(X,repeat=3))
    # Independent exhaustive check: a subsquare with rows A, containing column b,
    # must have symbols C=A*b and columns B=a\\C for any a in A.
    direct=set()
    for A in SS:
        a=min(A)
        for b in X:
            C=frozenset(T[x][b] for x in A)
            B=frozenset(y for y in X if T[a][y] in C)
            if all(frozenset(T[x][y] for y in B)==C for x in A):
                direct.add((A,B,C))
    # Enumerate canonical subgroups via translation generators: if |orbit|=|A|,
    # A is necessarily the full set of translations in <L_x:x in A>.
    normalized=set()
    for A in SS:
        if 0 not in A: continue
        unseen=set(X)
        while unseen:
            O=orbit(T,A,min(unseen)); unseen-=O
            if len(O)==len(A): normalized.add((A,O))
    reconstructed=set()
    for A,O in normalized:
        for a in X:
            B=frozenset(T[y][a] for y in O)
            reconstructed.add((frozenset(T[a][x] for x in A),B,
                               frozenset(T[a][y] for y in B)))
    assert reconstructed==direct
    counts=Counter(len(A) for A,B,C in direct)
    anchored=Counter(len(A) for A,O in normalized)
    assert all(k*counts[k]==n*anchored[k] for k in X|{n})
    # Check independent two-anchor isotope criterion for every a,b and subset C.
    isotope=Counter()
    for a,b in product(X,repeat=2):
        right={T[x][b]:x for x in X}; left={T[a][y]:y for y in X}
        e=T[a][b]
        for C in SS:
            if e not in C: continue
            if all(T[right[u]][left[v]] in C for u,v in product(C,repeat=2)):
                assert (frozenset(right[u] for u in C),frozenset(left[v] for v in C),C) in direct
                isotope[len(C)]+=1
    assert all(k*k*counts[k]==isotope[k] for k in counts)
    return sorted(counts.items()),sorted(anchored.items()), sorted(isotope.items())

if __name__=='__main__':
    for name,T in [('C6', [[(i+j)%6 for j in range(6)] for i in range(6)]),('M(S3,2)',chein())]:
        print(name, 'N_k, normalized count, two-anchor count:',check(T))
    print('All checks passed.')
