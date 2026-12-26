"""Independent check of the four polygons in README.md by boundary jumps."""
# CLAIM: All 3n images of the eight convex cells tile the stated n-gon for odd n >= 5.
# REDUCED_EXPR: Signed endpoint jumps of 3 copies minus one exterior edge, modulo rotations.
# METHOD: integer Laurent polynomials, w=-exp(pi*i/n), no numerical specialization.
# FREE_VARS: w a formal variable, evaluated only in the proof of the orbit interpretation.
# ORACLE_SOURCE: literal prototype table, no choice of fundamental sector or of representatives.
# ORACLE_INDEPENDENCE: winding-number criterion instead of the geometric three-point grouping.
# BRIDGES: directions, orientations and simplicity established separately for theta in (0,pi/5].
# TEETH: delete each of the 8 cells and move the translated copies.
# VERDICT: symbolic-proof when the dictionary is zero and the geometric hypotheses hold.
from collections import Counter


def add(*polynomials):
    sums = Counter()
    for poly in polynomials:
        sums.update(poly)
    return {k: v for k, v in sums.items() if v}


def scale(p, number=1, shift=0, reflect=False):
    return {shift + (-k if reflect else k): number * v for k, v in p.items() if number * v}


def r(k, n=1):
    return {k: (-n if k % 2 else n)} if n else {}


def cells():
    # Twice the coordinates. Each tuple is (constant, slope, direction, sign in A/B,
    # extra L times the direction, orientation of [bottom 1, bottom 2, top 2, top 1]).
    for a, b, direction, sign, extra, orient in (
        ({}, 1, add(r(1),r(0,-1)), 1, {}, 1),
        ({}, 1, add(r(-1),r(0,-1)), 1, {}, -1),
        ({}, -1, add(r(0),r(1,-1)), -1, {}, 1),
        ({}, -1, add(r(0),r(-1,-1)), -1, {}, -1),
        (r(-1,6), 1, add(r(-3),r(0,-1)), 1, add(r(-2,3),r(-1,-3)), -1),
        (add(r(-1,6),r(0,6)), -1, add(r(0),r(-1,-1)), -1, {}, -1),
        (r(1,-6), -1, add(r(0),r(3,-1)), -1, add(r(1,3),r(2,-3)), 1),
        (add(r(1,-6),r(0,-6)), 1, add(r(1),r(0,-1)), 1, {}, 1),
    ):
        bottom = [add(a,r(0,2*b*s)) for s in (1,2)]
        top = [add(bottom[s-1],scale(direction,s+sign),extra) for s in (2,1)]
        vertices = bottom + top
        if vertices[-1] == vertices[0]:
            vertices.pop()
        yield vertices[::orient]


def check(omit=0, move=2, even_test=False):
    counts = Counter()

    def edge(p, q, weight=1):
        d = add(q, scale(p,-1))
        k = max(d)+min(d)
        sig = 1 if d[max(d)] == d[min(d)] else -1
        assert d == scale(d,sig,k,True)
        for vertex, val in ((p,weight), (q,-weight)):
            if vertex:
                j = min(vertex)
                if even_test:
                    j -= j % 2
                key = (tuple(sorted(scale(vertex,1,-j).items())),sig,k-2*j)
            else:
                key = ((),sig,k % 4 if even_test else 0)
            counts[key] += val

    for i, vertices in enumerate(cells(),1):
        if omit == i:
            continue
        translated = [add(z,r(0,move)) for z in vertices]
        reflected = [scale(z,-1,1,True) for z in translated[::-1]]
        for polygon in (vertices,translated,reflected):
            for p,q in zip(polygon,polygon[1:]+polygon[:1]):
                edge(p,q)
    edge(add(r(1,6),r(2,6)),add(r(3,6),r(4,6)),-1)
    return len(counts),sum(value != 0 for value in counts.values())


if __name__ == '__main__':
    outcome = check()
    mutations = [check(omit=i)[1] for i in range(1,9)] + [check(move=3)[1]]
    print("keys, nonzero",outcome)
    print("nonzero on deleting cells 1..8, changing motion",mutations)
    print("unmatched formal keys if rotations restricted to even powers",check(even_test=True))
    assert outcome[1] == 0 and all(mutations)

