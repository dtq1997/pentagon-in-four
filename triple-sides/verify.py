"""Exact Laurent-polynomial verification of the 3n-dissection for all n >= 4.

Two symbolic checks are performed without fixing a numerical value of n:

1. Even n >= 4 (in Z[r, r^{-1}], where r = exp(2*pi*i/n), coordinates doubled):
   Verifies that the 3n copies r^j P, r^j conj(P), r^j(P + 1) of P = T U (-Q)
   cancel all interior oriented boundaries and match the outer regular n-gon,
   modulo the cyclic rotation group <r> (which contains -1 = r^{n/2}).

2. Odd n >= 5 (in Z[w, w^{-1}], where w = -exp(pi*i/n), coordinates doubled):
   Verifies that the 3n copies of the eight convex cells (merged in pairs into
   four simple polygons) cancel all interior oriented boundaries and match the
   outer regular n-gon, modulo the cyclic rotation group <w> = <r^2>.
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
    """Return coeff * r^k in Z[w, w^{-1}] for odd n, using r = -w."""
    return {k: (-coeff if k % 2 else coeff)} if coeff else {}


def check_even_boundary(omit=0, shift=2):
    """Return (orbit_count, nonzero_count) for even n >= 4 in Z[r, r^{-1}]."""
    # Doubled coordinates: 2M = 1 + r, outer vertices 6 * r^j.
    # Counterclockwise orientations: T = (0, 2*conj(M), 2), -Q = (-4, -6, -6M, -4M).
    triangle = [{}, {0: 1, -1: 1}, {0: 2}]
    neg_trapezoid = [{0: -4}, {0: -6}, {0: -3, 1: -3}, {0: -2, 1: -2}]
    even_cells = (triangle, neg_trapezoid)

    counts = Counter()

    def add_edge(p, q, weight=1):
        d = add(q, scale(p, -1))
        k = max(d) + min(d)
        sig = 1 if d[max(d)] == d[min(d)] else -1
        assert d == scale(d, sig, k, True)
        for vertex, val in ((p, weight), (q, -weight)):
            if vertex:
                low = min(vertex)
                # Normalize modulo <-1, r>, since -1 = r^{n/2} belongs to <r>.
                sgn = 1 if vertex[low] > 0 else -1
                canon = tuple(sorted(scale(vertex, sgn, -low).items()))
                key = (canon, sig, k - 2 * low)
            else:
                key = ((), sig, k % 2)
            counts[key] += val

    for idx, vertices in enumerate(even_cells, 1):
        if idx == omit:
            continue
        conjugated = [scale(z, 1, 0, True) for z in vertices[::-1]]
        translated = [add(z, {0: shift}) for z in vertices]
        for polygon in (vertices, conjugated, translated):
            for p, q in zip(polygon, polygon[1:] + polygon[:1]):
                add_edge(p, q)

    # One counterclockwise edge of the doubled outer n-gon, with weight -1.
    add_edge({0: 6}, {1: 6}, -1)
    return len(counts), sum(value != 0 for value in counts.values())


def cells():
    """Yield counterclockwise doubled vertices of the eight odd-n convex cells."""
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
    """Return (orbit_count, nonzero_count) for odd n >= 5 in Z[w, w^{-1}]."""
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
    even_orbits, even_nonzero = check_even_boundary()
    assert even_nonzero == 0
    for idx in (1, 2):
        assert check_even_boundary(omit=idx)[1] > 0
    assert check_even_boundary(shift=3)[1] > 0

    odd_orbits, odd_nonzero = check_boundary()
    assert odd_nonzero == 0
    for idx in range(1, 9):
        assert check_boundary(omit=idx)[1] > 0
    assert check_boundary(shift=3)[1] > 0

    print(f"Even n >= 4 verified: {even_orbits} formal boundary orbits, {even_nonzero} nonzero.")
    print(f"Odd  n >= 5 verified: {odd_orbits} formal boundary orbits, {odd_nonzero} nonzero.")
