"""Exact Laurent-polynomial verification of the 3n-dissection for odd n >= 5.

Works in Z[w, w^{-1}] where w = -exp(pi*i/n). All coordinates are doubled so
every vertex of the eight convex cells, their translated and reflected copies,
and the outer boundary edge is an integer Laurent polynomial. Verifies that
all formal endpoint jump coefficients vanish modulo the cyclic group <w>,
independently of odd n >= 5.
"""
from collections import Counter


def add(*polynomials):
    sums = Counter()
    for poly in polynomials:
        sums.update(poly)
    return {k: v for k, v in sums.items() if v}


def scale(poly, number=1, shift=0, reflect=False):
    return {
        shift + (-k if reflect else k): number * v
        for k, v in poly.items()
        if number * v
    }


def r_pow(k, coeff=1):
    """Return coeff * r^k in Z[w, w^{-1}], using r = -w."""
    return {k: (-coeff if k % 2 else coeff)} if coeff else {}


def cells():
    """Yield counterclockwise vertices (doubled) of the eight convex cells."""
    specs = (
        ({}, 1, add(r_pow(1), r_pow(0, -1)), 1, {}, 1),
        ({}, 1, add(r_pow(-1), r_pow(0, -1)), 1, {}, -1),
        ({}, -1, add(r_pow(0), r_pow(1, -1)), -1, {}, 1),
        ({}, -1, add(r_pow(0), r_pow(-1, -1)), -1, {}, -1),
        (r_pow(-1, 6), 1, add(r_pow(-3), r_pow(0, -1)), 1, add(r_pow(-2, 3), r_pow(-1, -3)), -1),
        (add(r_pow(-1, 6), r_pow(0, 6)), -1, add(r_pow(0), r_pow(-1, -1)), -1, {}, -1),
        (r_pow(1, -6), -1, add(r_pow(0), r_pow(3, -1)), -1, add(r_pow(1, 3), r_pow(2, -3)), 1),
        (add(r_pow(1, -6), r_pow(0, -6)), 1, add(r_pow(1), r_pow(0, -1)), 1, {}, 1),
    )
    for base, slope, direction, sign, extra, orient in specs:
        bottom = [add(base, r_pow(0, 2 * slope * s)) for s in (1, 2)]
        top = [add(bottom[s - 1], scale(direction, s + sign), extra) for s in (2, 1)]
        vertices = bottom + top
        if vertices[-1] == vertices[0]:
            vertices.pop()
        yield vertices[::orient]


def check_boundary(omit=0, shift=2):
    """Return (orbit_count, nonzero_count) for formal boundary endpoint jumps."""
    counts = Counter()

    def add_edge(p, q, weight=1):
        d = add(q, scale(p, -1))
        k = max(d) + min(d)
        sig = 1 if d[max(d)] == d[min(d)] else -1
        assert d == scale(d, sig, k, True)
        for vertex, val in ((p, weight), (q, -weight)):
            if vertex:
                low = min(vertex)
                key = (tuple(sorted(scale(vertex, 1, -low).items())), sig, k - 2 * low)
            else:
                key = ((), sig, 0)
            counts[key] += val

    for idx, vertices in enumerate(cells(), 1):
        if omit == idx:
            continue
        translated = [add(z, r_pow(0, shift)) for z in vertices]
        reflected = [scale(z, -1, 1, True) for z in translated[::-1]]
        for polygon in (vertices, translated, reflected):
            for p, q in zip(polygon, polygon[1:] + polygon[:1]):
                add_edge(p, q)

    # One counterclockwise edge of the doubled regular n-gon, with weight -1.
    add_edge(add(r_pow(1, 6), r_pow(2, 6)), add(r_pow(3, 6), r_pow(4, 6)), -1)
    return len(counts), sum(value != 0 for value in counts.values())


if __name__ == "__main__":
    orbits, nonzero = check_boundary()
    assert nonzero == 0
    for idx in range(1, 9):
        assert check_boundary(omit=idx)[1] > 0
    assert check_boundary(shift=3)[1] > 0
    print(f"Verified: {orbits} formal boundary orbits, {nonzero} nonzero coefficients.")
