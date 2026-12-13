"""Exact arithmetic for 'A bound of 194/73 for the triangle packing and covering problem'.

Run python3 anc/check.py. No third-party packages are used.
The graph-theoretic cover constructions are mathematical inputs. This
script verifies their linear combinations, two numerical points, and local probabilities.
The rows are linear, so evaluating on each coordinate vector is exact.
"""
from fractions import Fraction as F
from itertools import product

names = 'k tau a p u h y lam b j f eta c3'.split()
rows = ('R', 'C', 'P', 'D', 'E', 'M', 'T', 'S')


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def residuals(v, link_cost, flip_average):
    """Each expression is left side minus right side, in the order above.
    For the averaged version the varying quantities denote means.
    """
    k, tau, a, p, u, h, y, lam, b, j, f, eta, c3 = v
    ell = k - eta
    t = ell - a - p
    repair = (u + y - lam)*F(1, 2) if flip_average else u
    return (
        tau + a + u - 3*k,
        8*tau + 8*h + 9*y - (12*k + 12*a + 12*p + link_cost*u + lam + 3*j + f),
        tau + lam + h + b - (3*ell + j),
        tau + p - (3*ell + h + y),
        tau + p + a - u - 2*t - (3*ell + h + y + repair),
        tau + 2*a + p + j + f + c3 - (4*k + 6*eta),
        4*tau + 6*a + 3*p + 2*b + 4*j + 4*f - (15*k + 27*eta),
        5*tau + 6*a + 3*p + 9*j + 3*f - (18*k + 36*eta),
    )


certificates = [
    # Link cost, averaged, weights R C P D E M T S,
    # target coefficients on tau, k (negated), eta, c3, y-lam, b-j, f.
    (F(9, 2), False, (51, 10, 4, 81, 3, 30, 0, 0), (249, 663, 90, 30, 6, 4, 20)),
    (F(4), False, (24, 5, 1, 39, 2, 15, 0, 0), (121, 322, 40, 15, 4, 1, 10)),
    (F(4), True, (42, 9, 1, 69, 4, 27, 0, 0), (215, 572, 68, 27, 6, 1, 18)),
    (F(4), True, (102, 18, 5, 129, 20, 0, 9, 0), (436, 1159, 259, 0, 3, 23, 18)),
    (F(4), True, (18, 3, 1, 21, 4, 0, 0, 1), (73, 194, 50, 0, 0, 1, 0)),
]

for link, avg, weights, target in certificates:
    denom, numer, ne, nc, ny, nb, nf = target
    require(min(weights) >= 0 and min(target) >= 0, 'negative multiplier')
    expected = dict(k=-numer, tau=denom, eta=ne, c3=nc, y=ny, lam=-ny, b=nb, j=-nb, f=nf)
    for col in names:
        unit = [F(int(x == col)) for x in names]
        row_values = residuals(unit, link, avg)
        require(len(row_values) == len(weights), 'row count')
        k, tau, a, p, u, h, y, lam, b, j, f, eta, c3 = unit
        delta = 2*a+p+3*eta-k
        require(4*row_values[5]-4*c3+2*b-delta == row_values[6], 'T from M')
        require(5*row_values[5]-5*c3+4*j-2*f-2*delta == row_values[7], 'S from M')
        coefficient = sum(w*r for w, r in zip(weights, row_values))
        require(coefficient == expected.get(col, 0), (col, weights, coefficient))
    print('Coefficient identity verified:', F(numer, denom),
          '   difference from 8/3:', F(8, 3)-F(numer, denom))

first = (215, 572, 55, 146, 18, 41, 32, 32, 32, 32, 0, 0, 0)
last = (1971, 5238, 501, 1350, 174, 0, 675, 675, 248, 248, 0, 0, 46)
r1, r2 = [dict(zip(rows, residuals(pt, F(4), True))) for pt in (first, last)]
require(all(r1[i] == 0 for i in 'RCPDEM'), 'old equality point')
require(r1['S'] == 46, 'violation of S at old point')
require(all(r2[i] == 0 for i in 'RCPDES'), 'new equality point')
require(max(r2.values()) == 0, 'remaining inequalities')
for pt, expected_t in ((first, 14), (last, 120)):
    require(pt[0]-pt[2]-pt[3]-pt[-2] == expected_t, 't')
print('Old and new equality points verified.')

# Check that the repair estimate cancels the two base counts.
for col in range(7):
    u, z, zp, y, yp, lam, lamp = (F(int(i == col)) for i in range(7))
    forward = (u-z + zp+yp-lamp)/2
    backward = (u-zp + z+y-lam)/2
    require((forward+backward)/2 == u/2+(y+yp-lam-lamp)/4, 'mean repair cost')

# Direct enumeration for the two-label probabilities used in the proof.
# Entries are gate endpoints. A dangerous event requires both crossings.
def cost(events):
    n = 1 + max(max(edge) for event in events for edge in event)
    labels = product((0, 1), repeat=n)
    hits = sum(any(all(c[a] != c[b] for a,b in ev) for ev in events) for c in labels)
    return F(8*hits, 2**n)

require(cost([[(0, 1), (0, 2)]]) == 2, 'one triangle')
require(cost([[(0, 1), (0, 2)], [(0, 1), (0, 3)]]) == 3, 'shared gate')
require(cost([[(0, 2), (1, 2)], [(0, 3), (1, 3)]]) == 3, 'shared red witness')
for w in (0, 1, 2):
    require(3*w + 4*(2-w) + 4*(1-F(1, 2**w)) <= 9, 'old pair cost')
    if w:
        require(3*w+4*(2-w) <= 7, 'new pair cost')
print('Averaging and local label costs verified.')
# In a blue four-cycle every choice of one from each opposite pair
# selects adjacent edges and has a unique red closing edge.
blue = [(0, 1), (1, 2), (2, 3), (3, 0)]
red = {frozenset([0, 2]), frozenset([1, 3])}
faces = set()
for e, f in product((blue[0], blue[2]), (blue[1], blue[3])):
    require(set(e) ^ set(f) in red, 'red diagonal')
    faces.add(frozenset(e+f))
require(len(faces) == 4, 'four realizable faces')

# For odd cycles check the rotation argument for lengths through 101.
# For arbitrary q>=5 the exact margin is (q-5)/(10*q).
for q in range(5, 102, 2):
    hits = [0]*q
    for z in range(q):
        chosen = {(i+z) % q for i in range(0, q-1, 2)}
        require(all((v+1) % q not in chosen for v in chosen), 'independence')
        for v in chosen:
            hits[v] += 1
    require(min(hits) == (q-1)//2 and F(min(hits), q) >= F(2,5), 'cycle')
require((F(2,5) - F(1,4))*8 == F(6,5), 'shared-hinge loss')
require(F(2,5)*2 - F(6,5) == -F(2,5), 'net f coefficient')
print('Four-face choices, odd cycles up to 101, and shared-hinge arithmetic verified.')
print('These checks do not certify the combinatorial lemmas.')
