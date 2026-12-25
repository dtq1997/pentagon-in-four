#!/usr/bin/env python3
"""Check the six congruent parts of a regular octagon of inradius 6.

Each line of prototype.txt describes one counterclockwise simple polygon.
Each quadruple (a, b, c, d) encodes a vertex (a + b sqrt(2), c + d sqrt(2)).
The 74 simple polygons form Q (72 interior connected components).
For r = exp(i pi/4), the six congruent copies are Q, -Q, conjugate(Q),
-conjugate(Q), r(Q + 2 + 2i), and -r(Q + 2 + 2i).

All boundaries are positively oriented. On each line the endpoint counts
determine the signed edge multiplicity, even for partially coincident edges.
If the sum of boundaries equals the outer boundary, winding numbers give
coverage exactly once off the edges. Taking closures includes the edges.
"""
from collections import Counter
from pathlib import Path

ZERO = (0, 0)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read_prototype():
    polygons = []
    for line in Path(__file__).with_name("prototype.txt").read_text().splitlines():
        if not line.strip():
            continue
        row = list(map(int, line.split()))
        require(len(row) >= 12 and len(row) % 4 == 0, "incomplete vertex")
        # Double the coordinates to keep 45-degree rotations integral.
        polygons.append([tuple(2 * t for t in row[i:i + 4]) for i in range(0, len(row), 4)])
    require(len(polygons) == 74, "expected 74 polygons")
    return polygons


def add(p, q):
    return tuple(a + b for a, b in zip(p, q))


def sub(p, q):
    return tuple(a - b for a, b in zip(p, q))


def mul(u, v):
    a, b = u
    c, d = v
    return a * c + 2 * b * d, a * d + b * c


def sign(u):
    a, b = u
    if a * b >= 0:
        return (a + b > 0) - (a + b < 0)
    return 1 if (a > 0) == (a * a > 2 * b * b) else -1


def cross(u, v):
    return sub(mul(u[:2], v[2:]), mul(u[2:], v[:2]))


def edges(p):
    return list(zip(p, p[1:] + p[:1]))


def area2(p):
    return tuple(map(sum, zip(*(cross(a, b) for a, b in edges(p)))))


def side(a, b, c):
    return sign(cross(sub(b, a), sub(c, a)))


def between(a, b, c):
    u, v = sub(c, a), sub(c, b)
    return sign(add(mul(u[:2], v[:2]), mul(u[2:], v[2:]))) <= 0


def meet(a, b, c, d):
    s, t = side(a, b, c), side(a, b, d)
    u, v = side(c, d, a), side(c, d, b)
    return ((s * t < 0 and u * v < 0) or (not s and between(a, b, c)) or
            (not t and between(a, b, d)) or (not u and between(c, d, a)) or
            (not v and between(c, d, b)))


def simple_ccw(p):
    n = len(p)
    require(n >= 3 and len(set(p)) == n and sign(area2(p)) > 0, "vertices or orientation")
    for i, (a, b) in enumerate(edges(p)):
        require(side(p[i - 1], a, b) != 0, "straight or doubled corner")
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            require(not meet(a, b, p[j], p[(j + 1) % n]), "self-intersection")


def rot45(p):
    """Rotate counterclockwise by 45 degrees."""
    a, b, c, d = p
    require((a - c) % 2 == 0 and (a + c) % 2 == 0, "unexpected denominator")
    return b - d, (a - c) // 2, b + d, (a + c) // 2


def copies(proto):
    shift = (4, 0, 4, 0)
    yield proto
    yield [[tuple(-x for x in p) for p in poly] for poly in proto]
    # Reverse each reflected boundary to restore counterclockwise order.
    yield [[(a, b, -c, -d) for a, b, c, d in reversed(poly)] for poly in proto]
    yield [[(-a, -b, c, d) for a, b, c, d in reversed(poly)] for poly in proto]
    shifted_rot = [[rot45(add(p, shift)) for p in poly] for poly in proto]
    yield shifted_rot
    yield [[tuple(-x for x in p) for p in poly] for poly in shifted_rot]


def check(proto):
    for poly in proto:
        simple_ccw(poly)
    # Inradius 12 after doubling: half-side is 12 tan(22.5 degrees) = -12 + 12 sqrt(2).
    host = [
        (12, 0, 12, -12), (12, 0, -12, 12), (-12, 12, 12, 0), (12, -12, 12, 0),
        (-12, 0, -12, 12), (-12, 0, 12, -12), (12, -12, -12, 0), (-12, 12, -12, 0),
    ]
    axes = [(1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 0), (0, -1, 0, 1)]
    counts = Counter()

    def add_boundary(poly, weight):
        for a, b in edges(poly):
            directions = [k for k, axis in enumerate(axes) if cross(axis, sub(b, a)) == ZERO]
            require(len(directions) == 1, "zero edge or unknown direction")
            k = directions[0]
            counts[k, a] -= weight
            counts[k, b] += weight

    add_boundary(host, -1)
    parts = list(copies(proto))
    require(len(parts) == 6, "expected six parts")
    for part in parts:
        for poly in part:
            add_boundary(poly, 1)
    require(not any(counts.values()), "uncancelled edge endpoints")
    area = tuple(map(sum, zip(*(area2(p) for p in proto))))
    require(tuple(6 * x for x in area) == area2(host), "area mismatch")


if __name__ == "__main__":
    check(read_prototype())
    print("Six congruent parts. Boundary and area differences are zero.")
