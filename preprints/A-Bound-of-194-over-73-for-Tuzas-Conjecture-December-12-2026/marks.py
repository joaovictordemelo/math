"""Finite check of the replacement choices in the marked packing lemma.

Run python3 anc/marks.py.  This checks local disjointness only, not the
maximization, the bound on mark losses, or the rest of the paper.

Fix a missed triangle J=azv meeting a tetrahedron abzx on az.  Relabeling
the base and hinge endpoints makes this choice general.  First consider
one tetrahedron and either 0, 1, or 2 triangle replacements for the other
sides of J.  Then consider a second tetrahedron sharing the hinge.  In
that case only 0 or 1 triangle replacement is possible.  Tetrahedra that
do not share any edge cannot conflict directly with one another.

A third vertex on an additional owner meeting J must be outside the
tetrahedra it touches, and must differ from the other owner's third
vertex, since the two sides of J share an endpoint.  Use the labels c,d
for these vertices.  The extra vertices in their triangle marks may
coincide with previous vertices or with each other, so we include two
fresh labels.  We relax restrictions from all other parts of the graph.
"""
from itertools import combinations, product


def edge(a, b):
    if a == b:
        raise ValueError('loop')
    return frozenset((a, b))


def clique(vertices):
    return frozenset(edge(a, b) for a, b in combinations(vertices, 2))


def require(test, info):
    if not test:
        raise ArithmeticError(info)


J = clique('azv')
# An owner using x instead of z in the second tetrahedron has
# no eligible edge adjacent to az.
require(all(not (edge('a', 'z') & edge(b, 'x')) for b in 'vw'), 'opposite owners')


def trials(pair):
    tetra = ['abzx'] + (['vwzx'] if pair else [])
    owners = [clique(t[:3]) for t in tetra]
    specified = {edge('z','x')} | {edge(t[0],t[1]) for t in tetra}
    sides = ['av'] if pair else ['av', 'zv']
    vertices = set('azv' + ''.join(tetra))
    prescribed = [((clique(a+b+x)), clique(b+z+x)) for a,b,z,x in tetra]
    for count in range(len(sides)+1):
        tested = 0
        for active in combinations(sides, count):
            new = [side + lab for side,lab in zip(active, 'cd')]
            places = vertices | set('cd'[:count]) | set('ef'[:count])
            packing = owners + list(map(clique, new))
            occupied = frozenset().union(*packing)
            require(len(occupied) == 3*len(packing), 'owner clash')
            options = []
            for owner in new:
                choices = set()
                for a,b in combinations(owner,2):
                    spine = edge(a,b)
                    if spine in J:
                        continue
                    tip, = set(owner)-spine
                    for apex in sorted(places-set(owner)):
                        mark = clique((a,b,apex))
                        if mark & specified or mark & occupied != {spine}:
                            continue
                        if edge(apex,tip) in J:
                            continue  # the opposite edge is in the proposed cover
                        require(not mark & J, 'two-face rule')
                        choices.add(mark)
                options.append(choices)
            for marks in product(*options):
                used = frozenset().union(*marks)
                if len(used) < 3*count:  # triangle marks must be disjoint
                    continue
                tested += 1
                # Follow the rule in the proof. Pick abx unless blocked.
                picked = [prefer if not prefer & used else backup
                          for prefer,backup in prescribed]
                union = J.union(used,*picked)
                require(len(union) == 3*(1+count+len(tetra)), (tetra,new,marks,picked))
                for face,owner in zip(picked,owners):
                    require(face & occupied == face & owner and len(face & owner)==1,
                            'tetrahedral replacement')
        require(tested, 'empty test class')
        yield (len(tetra),count,tested)


if __name__ == '__main__':
    total = 0
    for shared in (False,True):
        for n,d,checks in trials(shared):
            print('Tetrahedra:',n,'triangle marks:',d,'labeled choices checked:',checks)
            total += checks
    print('All',total,'local choices passed. This is not a proof of the full bound.')
