"""Check the four-part dissection using integer arithmetic only.

Each point (a,b,c,d) stands for ((a+b*t) + (c+d*t)*z)/8, where
z = exp(2*pi*i/5) and t = z + conjugate(z) = (sqrt(5)-1)/2.
Pairs (a,b) denote a+b*t.  No graphics or third-party libraries are used.
"""

from itertools import combinations
from pathlib import Path
import sys


def subtract(p, q):
    return tuple(a - b for a, b in zip(p, q))


def product(p, q):
    a, b = p
    c, d = q
    return a*c + b*d, a*d + b*c - b*d  # t^2 = 1 - t


def sign(pair):
    """Sign of 2*(a+b*t) = (2*a-b) + b*sqrt(5)."""
    a, b = pair
    x = 2*a - b
    if x*b >= 0:
        return (x + b > 0) - (x + b < 0)
    dominant = x if x*x > 5*b*b else b
    return 1 if dominant > 0 else -1


def det(u, v):
    # The common positive Euclidean scale sin(72 degrees)/64 is omitted.
    return subtract(product(u[:2], v[2:]), product(u[2:], v[:2]))


def side(a, b, c):
    return sign(det(subtract(b, a), subtract(c, a)))


def rotate(p):
    """Multiply by z, using z^2 = t*z - 1."""
    a, b, c, d = p
    return -c, -d, a+d, b+c-d


def reflect(p):
    """Complex conjugation, using conjugate(z) = t - z."""
    a, b, c, d = p
    return a+d, b+c-d, -c, -d


def turn(p):
    """Rotate by 144 degrees about A = (1+z^2)/4 = t*z/4."""
    centre = (0, 0, 0, 2)
    offset = rotate(rotate(subtract(p, centre)))
    return tuple(a + b for a, b in zip(centre, offset))


def edges(poly):
    return zip(poly, poly[1:] + poly[:1])


def doubled_area(poly):
    terms = [det(a, b) for a, b in edges(poly)]
    return tuple(map(sum, zip(*terms)))


def read_atoms(path):
    atoms = []
    for line_number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        row = list(map(int, line.split()))
        if len(row) < 12 or len(row) % 4:
            raise ValueError(f"Malformed polygon on line {line_number}")
        poly = [tuple(row[j:j+4]) for j in range(0, len(row), 4)]
        if len(set(poly)) != len(poly):
            raise ValueError(f"Repeated vertex on line {line_number}")
        atoms.append(poly)
    if not atoms:
        raise ValueError("Empty certificate")
    return atoms


def check_atom(poly, pentagon, index):
    for a, b in edges(poly):
        if any(side(a, b, c) <= 0 for c in poly if c != a and c != b):
            raise ValueError(f"Cell {index} is not strictly convex and counterclockwise")
    for a, b in edges(pentagon):
        if any(side(a, b, c) < 0 for c in poly):
            raise ValueError(f"Cell {index} extends outside the pentagon")


def separates(left, right):
    # All of left is on or to the left of each directed edge.
    return any(all(side(a, b, c) <= 0 for c in right) for a, b in edges(left))


def overlap_length_positive(a, b, c, d):
    """Test for a shared segment. A single point does not join two pieces."""
    if side(a, b, c) or side(a, b, d):
        return False
    axis = slice(0, 2) if a[:2] != b[:2] else slice(2, 4)
    x, y, u, v = (w[axis] for w in (a, b, c, d))
    if sign(subtract(x, y)) > 0:
        x, y = y, x
    if sign(subtract(u, v)) > 0:
        u, v = v, u
    return sign(subtract(y, u)) > 0 and sign(subtract(v, x)) > 0


def component_count(atoms):
    adjacent = [set() for _ in atoms]
    for i, j in combinations(range(len(atoms)), 2):
        if any(overlap_length_positive(a, b, c, d)
               for a, b in edges(atoms[i]) for c, d in edges(atoms[j])):
            adjacent[i].add(j)
            adjacent[j].add(i)
    unused = set(range(len(atoms)))
    count = 0
    while unused:
        stack = [unused.pop()]
        count += 1
        while stack:
            neighbours = adjacent[stack.pop()] & unused
            unused.difference_update(neighbours)
            stack.extend(neighbours)
    return count


def verify(atoms):
    pentagon = [(8, 0, 0, 0)]
    for _ in range(4):
        pentagon.append(rotate(pentagon[-1]))
    images = (lambda p: p, turn, reflect, lambda p: reflect(turn(p)))
    cells = []
    for transform in images:
        for poly in atoms:
            copy = [transform(p) for p in poly]
            if sign(doubled_area(copy)) < 0:
                copy.reverse()
            check_atom(copy, pentagon, len(cells) + 1)
            cells.append(copy)
    total_area = tuple(map(sum, zip(*(doubled_area(q) for q in cells))))
    if total_area != doubled_area(pentagon):
        raise ValueError("The areas do not add up to the area of the pentagon")
    pairs = 0
    for i, j in combinations(range(len(cells)), 2):
        p, q = cells[i], cells[j]
        if not (separates(p, q) or separates(q, p)):
            raise ValueError(f"No separating edge for cells {i+1} and {j+1}")
        pairs += 1
    return len(cells), pairs, component_count(atoms)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("Usage: python3 verify.py [prototype.txt]")
    filename = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("prototype.txt")
    try:
        cells, pairs, count = verify(read_atoms(filename))
    except (ValueError, OSError) as error:
        sys.exit(f"FAIL: {error}")
    print(f"PASS | 4 congruent parts | {count} interior components per part")
    print(f"{cells} convex cells inside the pentagon | {pairs} pairs with disjoint interiors")
    print("The sum of the cell areas equals the pentagon area exactly.")
