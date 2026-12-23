#!/usr/bin/env python3
"""Deterministic certificate generator for Pentagon/Data.lean.

Reads a polygon table in the format of prototype.txt (defaulting to prototype.txt)
and generates Pentagon/Data.lean (exact prototype coordinates + unified triangle-leaf
BSP certificate) without fixing polygon or tree counts.
"""

from fractions import Fraction
from math import gcd
from pathlib import Path
import sys
import verify


class QTau:
    """Exact element a + b*tau of Q(tau), where tau = (sqrt(5) - 1)/2, tau^2 = 1 - tau."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = a.numerator if getattr(a, "denominator", 1) == 1 else a
        self.b = b.numerator if getattr(b, "denominator", 1) == 1 else b

    def __add__(self, o):
        return QTau(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return QTau(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QTau(-self.a, -self.b)

    def __mul__(self, o):
        return QTau(
            self.a * o.a + self.b * o.b,
            self.a * o.b + self.b * o.a - self.b * o.b,
        )

    def inv(self):
        norm = self.a * self.a - self.a * self.b - self.b * self.b
        return QTau(Fraction(self.a - self.b, norm), Fraction(-self.b, norm))

    def __truediv__(self, o):
        return self * o.inv()

    def sgn(self):
        if self.a == 0 and self.b == 0:
            return 0
        x = 2 * self.a - self.b
        b = self.b
        if x * b >= 0:
            s = x + b
            return 1 if s > 0 else (-1 if s < 0 else 0)
        dom = x if x * x > 5 * b * b else b
        return 1 if dom > 0 else -1

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def to_int_pair(self):
        da = getattr(self.a, "denominator", 1)
        db = getattr(self.b, "denominator", 1)
        if da != 1 or db != 1:
            raise ValueError("This certificate needs a split point outside the current 1/8 grid.")
        na = getattr(self.a, "numerator", self.a)
        nb = getattr(self.b, "numerator", self.b)
        return int(na), int(nb)


def lcm(x, y):
    return abs(x * y) // gcd(x, y)


def to_pt(p):
    return (QTau(p[0], p[1]), QTau(p[2], p[3]))


def pt_to_quad(pt):
    a, b = pt[0].to_int_pair()
    c, d = pt[1].to_int_pair()
    return (a, b, c, d)


def side_pt(a, b, c):
    x, y = a
    u, v = b
    w, t = c
    p, q = u.a - x.a, u.b - x.b
    r, s = t.a - y.a, t.b - y.b
    i, j = v.a - y.a, v.b - y.b
    k, m = w.a - x.a, w.b - x.b
    return QTau(p * r + q * s - i * k - j * m, p * s + q * r - q * s - i * m - j * k + j * m)


def clip_poly_tracked(poly, edges_src, a, b):
    vals = [side_pt(a, b, p) for p in poly]
    sgns = [v.sgn() for v in vals]
    n = len(poly)

    def build_side(want_pos, split_line):
        out_pts, out_src = [], []
        for i in range(n):
            p, q = poly[i], poly[(i + 1) % n]
            vp, vq = vals[i], vals[(i + 1) % n]
            sp, sq = sgns[i], sgns[(i + 1) % n]
            in_p = (sp >= 0) if want_pos else (sp <= 0)
            in_q = (sq >= 0) if want_pos else (sq <= 0)
            strict_p = (sp > 0) if want_pos else (sp < 0)
            strict_q = (sq > 0) if want_pos else (sq < 0)
            if in_p:
                if in_q:
                    out_pts.append(p)
                    out_src.append(edges_src[i])
                else:
                    out_pts.append(p)
                    if strict_p:
                        lam = vp / (vp - vq)
                        inter = (p[0] + lam * (q[0] - p[0]), p[1] + lam * (q[1] - p[1]))
                        out_src.append(edges_src[i])
                        out_pts.append(inter)
                        out_src.append(split_line)
                    else:
                        out_src.append(split_line)
            else:
                if strict_q:
                    lam = vp / (vp - vq)
                    inter = (p[0] + lam * (q[0] - p[0]), p[1] + lam * (q[1] - p[1]))
                    out_pts.append(inter)
                    out_src.append(edges_src[i])
        clean_pts, clean_src = [], []
        for i in range(len(out_pts)):
            if out_pts[i] != out_pts[(i + 1) % len(out_pts)]:
                clean_pts.append(out_pts[i])
                clean_src.append(out_src[i])
        return clean_pts, clean_src

    return build_side(True, (a, b)), build_side(False, (b, a))


def poly_in_cell(poly, cell):
    m = len(cell)
    return all(side_pt(cell[i], cell[(i + 1) % m], p).sgn() >= 0 for i in range(m) for p in poly)


def compute_edge_align(ctx, u, v, src_line):
    line_idx = ctx.index(src_line)
    A, B = src_line
    assert side_pt(A, B, u).sgn() == 0
    dx1, dy1 = v[0] - u[0], v[1] - u[1]
    dx2, dy2 = B[0] - A[0], B[1] - A[1]
    ratio = (dx1 / dx2) if dx2.sgn() != 0 else (dy1 / dy2)
    assert ratio.sgn() > 0
    assert dx1 == ratio * dx2 and dy1 == ratio * dy2
    ra = Fraction(ratio.a)
    rb = Fraction(ratio.b)
    d_int = lcm(ra.denominator, rb.denominator)
    na = int((ra * d_int).numerator)
    nb = int((rb * d_int).numerator)
    g = gcd(d_int, gcd(abs(na), abs(nb)))
    d_int //= g
    na //= g
    nb //= g
    assert d_int > 0
    return (line_idx, d_int, (na, nb))


def find_fan(u, cell):
    for k in range(1, len(cell) - 1):
        p0, p1, p2 = cell[0], cell[k], cell[k + 1]
        if (
            side_pt(p0, p1, p2).sgn() > 0
            and side_pt(p1, p2, u).sgn() >= 0
            and side_pt(p2, p0, u).sgn() >= 0
            and side_pt(p0, p1, u).sgn() >= 0
        ):
            return k
    raise AssertionError("Point not in any fan triangle of owner cell")


def build_bsp_ast(cells_q, pent_q):
    def triangulate(poly, srcs, ctx, owner):
        if len(poly) == 3:
            u0, u1, u2 = poly
            assert side_pt(u0, u1, u2).sgn() > 0
            e01 = compute_edge_align(ctx, u0, u1, srcs[0])
            e12 = compute_edge_align(ctx, u1, u2, srcs[1])
            e20 = compute_edge_align(ctx, u2, u0, srcs[2])
            f0 = find_fan(u0, cells_q[owner])
            f1 = find_fan(u1, cells_q[owner])
            f2 = find_fan(u2, cells_q[owner])
            return (
                "leaf",
                owner,
                pt_to_quad(u0),
                pt_to_quad(u1),
                pt_to_quad(u2),
                e01,
                e12,
                e20,
                f0,
                f1,
                f2,
            )
        a, b = poly[0], poly[2]
        (lp, ls), (rp, rs) = clip_poly_tracked(poly, srcs, a, b)
        return (
            "split",
            pt_to_quad(a),
            pt_to_quad(b),
            triangulate(lp, ls, [(a, b)] + ctx, owner),
            triangulate(rp, rs, [(b, a)] + ctx, owner),
        )

    def build(poly, srcs, ctx, surv):
        owners = [idx for idx in surv if poly_in_cell(poly, cells_q[idx])]
        if owners:
            return triangulate(poly, srcs, ctx, owners[0])
        best = None
        best_score = 10**9
        for idx in surv:
            c = cells_q[idx]
            for i in range(len(c)):
                a, b = c[i], c[(i + 1) % len(c)]
                sgns = [side_pt(a, b, p).sgn() for p in poly]
                if any(s > 0 for s in sgns) and any(s < 0 for s in sgns):
                    l_cnt = sum(1 for j in surv if any(side_pt(a, b, p).sgn() > 0 for p in cells_q[j]))
                    r_cnt = sum(1 for j in surv if any(side_pt(a, b, p).sgn() < 0 for p in cells_q[j]))
                    score = l_cnt + r_cnt + abs(l_cnt - r_cnt)
                    if score < best_score:
                        best_score = score
                        best = (a, b)
                    if score <= len(surv) + 2:
                        break
            if best and best_score <= len(surv) + 2:
                break
        assert best is not None
        a, b = best
        (lp, ls), (rp, rs) = clip_poly_tracked(poly, srcs, a, b)
        l_surv = [j for j in surv if any(side_pt(a, b, p).sgn() > 0 for p in cells_q[j])]
        r_surv = [j for j in surv if any(side_pt(a, b, p).sgn() < 0 for p in cells_q[j])]
        return (
            "split",
            pt_to_quad(a),
            pt_to_quad(b),
            build(lp, ls, [(a, b)] + ctx, l_surv),
            build(rp, rs, [(b, a)] + ctx, r_surv),
        )

    init_edges = [(pent_q[i], pent_q[(i + 1) % 5]) for i in range(5)]
    return build(pent_q, init_edges, list(init_edges), list(range(len(cells_q))))


def fmt_z_fast(n):
    if n >= 0:
        return f"(zp (nat_lit {n}))"
    return f"(zn (nat_lit {-n - 1}))"


def fmt_n_fast(n):
    return f"(nat_lit {n})"


def fmt_pt(q):
    return f"(qp {fmt_z_fast(q[0])} {fmt_z_fast(q[1])} {fmt_z_fast(q[2])} {fmt_z_fast(q[3])})"


def fmt_ea(ea):
    idx, d, (na, nb) = ea
    return f"(ea {fmt_n_fast(idx)} {fmt_z_fast(d)} {fmt_z_fast(na)} {fmt_z_fast(nb)})"


def tree_stats(node):
    if node[0] == "leaf":
        return (0, 1)
    ls, ll = tree_stats(node[3])
    rs, rl = tree_stats(node[4])
    return (1 + ls + rs, ll + rl)


def tree_size(node):
    if node[0] == "leaf":
        return 1
    return 1 + tree_size(node[3]) + tree_size(node[4])


def emit_chunked_trees(root_node, max_chunk=5):
    defs = []

    def go(node):
        if node[0] == "leaf":
            _, owner, u0, u1, u2, e01, e12, e20, f0, f1, f2 = node
            return (
                f"lf {fmt_n_fast(owner)} {fmt_pt(u0)} {fmt_pt(u1)} {fmt_pt(u2)} "
                f"{fmt_ea(e01)} {fmt_ea(e12)} {fmt_ea(e20)} "
                f"{fmt_n_fast(f0)} {fmt_n_fast(f1)} {fmt_n_fast(f2)}"
            )
        _, a, b, left, right = node
        l_expr = go_child(left)
        r_expr = go_child(right)
        return f"(sp {fmt_pt(a)} {fmt_pt(b)} {l_expr} {r_expr})"

    def go_child(node):
        if node[0] != "leaf" and tree_size(node) > max_chunk:
            body = go(node)
            name = f"bspSub{len(defs)}"
            defs.append(f"def CertificateData.{name} : BspTree :=\n  {body}")
            return name
        return f"({go(node)})" if node[0] == "leaf" else go(node)

    root_body = go(root_node)
    return defs, root_body


def main():
    if len(sys.argv) > 2:
        sys.exit("Usage: python3 gen_data.py [prototype.txt]")
    root = Path(__file__).resolve().parent
    src_path = Path(sys.argv[1]) if len(sys.argv) == 2 else (root / "prototype.txt")
    atoms = verify.read_atoms(src_path)
    verify.verify(atoms)

    pentagon = [(8, 0, 0, 0)]
    for _ in range(4):
        pentagon.append(verify.rotate(pentagon[-1]))
    images = (lambda p: p, verify.turn, verify.reflect, lambda p: verify.reflect(verify.turn(p)))
    cells = []
    for tr in images:
        for poly in atoms:
            copy = [tr(p) for p in poly]
            if verify.sign(verify.doubled_area(copy)) < 0:
                copy.reverse()
            cells.append(copy)

    pent_q = [to_pt(p) for p in pentagon]
    cells_q = [[to_pt(p) for p in c] for c in cells]
    tree = build_bsp_ast(cells_q, pent_q)
    n_splits, n_leaves = tree_stats(tree)

    lines = [
        "module",
        "",
        "public import Pentagon.Core",
        "",
        "@[expose] public section",
        "",
        "/-!",
        f"# Exact Coordinate Data from `{src_path.name}` and Unified BSP Certificate",
        "",
        f"Generated deterministically by `gen_data.py` ({len(atoms)} prototype polygons,",
        f"{n_splits} BSP splits, {n_leaves} triangle leaves).",
        "-/",
        "",
        "namespace Pentagon",
        "",
        "namespace CertificateData",
        "",
        "abbrev zp := Int.ofNat",
        "abbrev zn := Int.negSucc",
        "abbrev qp (a b c d : Int) : QPoint := QPoint.mk4 a b c d",
        "abbrev ea (i : Nat) (d na nb : Int) : EdgeAlign := ⟨i, d, ⟨na, nb⟩⟩",
        "abbrev sp := BspTree.split",
        "abbrev lf := BspTree.leaf",
        "",
        "end CertificateData",
        "",
        "open CertificateData",
        "",
        f"/-- Prototype convex polygon vertex lists ({len(atoms)} polygons). -/",
        "def prototypeRaw : List (List QPoint) := [",
    ]
    for i, poly in enumerate(atoms):
        comma = "," if i + 1 < len(atoms) else ""
        raw_comment = " ".join(f"{a} {b} {c} {d}" for (a, b, c, d) in poly)
        pts_str = ", ".join(fmt_pt(q) for q in poly)
        lines.append(f"  -- {raw_comment}")
        lines.append(f"  [{pts_str}]{comma}")
    lines.append("]")
    lines.append("")
    sub_defs, root_body = emit_chunked_trees(tree, max_chunk=5)
    for d in sub_defs:
        lines.append(d)
        lines.append("")
    lines.append(
        f"/-- Unified triangle-leaf BSP decomposition ({n_splits} splits, {n_leaves} leaves). -/"
    )
    lines.append("def pentagonBsp : BspTree :=")
    lines.append(f"  {root_body}")
    lines.append("")
    lines.append("set_option maxRecDepth 200000 in")
    lines.append("set_option maxHeartbeats 4000000 in")
    lines.append("/-- Kernel-checked verification of the finite coordinate and BSP certificate. -/")
    lines.append("theorem dissection_certificate_valid :")
    lines.append("    checkFullDissection prototypeRaw pentagonBsp = true :=")
    lines.append("  rfl")
    lines.append("")
    lines.append("end Pentagon")
    lines.append("")

    out_path = root / "Pentagon" / "Data.lean"
    out_path.write_text("\n".join(lines), encoding="utf-8")
    print(
        f"Wrote {out_path} ({len(atoms)} prototype polygons, "
        f"{n_splits} splits, {n_leaves} leaves)"
    )


if __name__ == "__main__":
    main()
