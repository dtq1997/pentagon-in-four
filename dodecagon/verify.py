#!/usr/bin/env python3
"""Check the nine congruent parts of a regular dodecagon of inradius 6.

Each line of prototype.txt describes one counterclockwise polygon. Each
quadruple (a,b,c,d) encodes a vertex (a + b sqrt(3), c + d sqrt(3)).
The three polygons form Q. For r = exp(i pi/6), take Q, r^2 conjugate(Q)
and r(Q + 4), then rotate this triple by 120 and 240 degrees.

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
        row = list(map(int, line.split()))
        require(len(row) % 4 == 0, "incomplete vertex")
        # Double the coordinates to keep all rotations integral.
        polygons.append([tuple(2 * t for t in row[i:i + 4]) for i in range(0, len(row), 4)])
    require(len(polygons) == 3, "expected three polygons")
    return polygons


def sub(p, q):
    return tuple(a - b for a, b in zip(p, q))


def mul(u, v):
    a, b = u
    c, d = v
    return a * c + 3 * b * d, a * d + b * c


def sign(u):
    a, b = u
    if a * b >= 0:
        return (a + b > 0) - (a + b < 0)
    return 1 if (a > 0) == (a * a > 3 * b * b) else -1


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
    return sign(mul(u[:2], v[:2])) <= 0 and sign(mul(u[2:], v[2:])) <= 0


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
        for j, (c, d) in enumerate(edges(p)):
            if 1 < j - i < n - 1:
                require(not meet(a, b, c, d), "self-intersection")


def turn(p, k):
    """Rotate by k multiples of 30 degrees."""
    for _ in range(k % 12):
        a, b, c, d = p
        nums = (3 * b - c, a - d, a + 3 * d, b + c)
        require(all(x % 2 == 0 for x in nums), "unexpected denominator")
        p = tuple(x // 2 for x in nums)
    return p


def copies(proto):
    for k in (0, 4, 8):
        yield [[turn(p, k) for p in poly] for poly in proto]
        # Reverse each reflected boundary to restore counterclockwise order.
        yield [[turn((a, b, -c, -d), k + 2) for a, b, c, d in reversed(poly)] for poly in proto]
        yield [[turn((a + 8, b, c, d), k + 1) for a, b, c, d in poly] for poly in proto]


def check(proto):
    for poly in proto:
        simple_ccw(poly)
    # At x = 6 the upper endpoint has y = 6 tan(15 degrees).
    host = [turn((12, 0, 24, -12), k) for k in range(12)]
    axes = [turn((2, 0, 0, 0), k) for k in range(6)]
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
    require(len(parts) == 9, "expected nine parts")
    for part in parts:
        for poly in part:
            add_boundary(poly, 1)
    require(not any(counts.values()), "uncancelled edge endpoints")
    area = tuple(map(sum, zip(*(area2(p) for p in proto))))
    require(tuple(9 * x for x in area) == area2(host), "area mismatch")


if __name__ == "__main__":
    check(read_prototype())
    print("Nine congruent parts. Boundary and area differences are zero.")
