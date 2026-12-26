<div align="center">

# Dividing a Regular $n$-Gon into $3n$ Congruent Parts

[中文](README.zh-CN.md) · [Pentagon in 15 parts](../pentagon-15/pentagon-15.svg) · [Pentagon single part](../pentagon-15/pentagon-15-focus.svg) · [Decagon in 30 parts](decagon-30.svg) · [Decagon single part](decagon-30-focus.svg) · [Symbolic verifier](verify.py)

<p>
  <a href="../pentagon-15/pentagon-15.svg"><img src="../pentagon-15/pentagon-15.svg" width="400" alt="Regular pentagon dissected into fifteen congruent parts."></a>
  <a href="../pentagon-15/pentagon-15-focus.svg"><img src="../pentagon-15/pentagon-15-focus.svg" width="400" alt="Regular pentagon in fifteen congruent parts with one part highlighted."></a>
  <br>
  <sub>A regular pentagon in fifteen congruent parts, with one part highlighted</sub>
</p>

</div>

**Proposition.** Every regular $n$-gon with $n \geqslant 3$ can be dissected into $3n$ congruent parts. Each part is a finite union of closed polygons with pairwise disjoint interiors across parts, and all parts are mutually congruent under planar isometries allowing reflections.
- When $n \geqslant 5$ is odd, each part can be chosen as the union of $4$ pairwise disjoint simple closed polygons having $6, 4, 5, 6$ vertices respectively, giving $21$ vertices in total independently of $n$.
- When $n \geqslant 4$ is even, each part can be chosen as the union of one right triangle and one right trapezoid, forming $2$ pairwise disjoint closed convex polygons with $7$ vertices in total independently of $n$.
- When $n = 3$, dividing the equilateral triangle by lines parallel to its sides gives $9$ congruent equilateral triangles.

We first present the direct geometric construction for odd $n \geqslant 5$, then the two-piece construction for even $n \geqslant 4$, and conclude with exact coordinates and a symbolic verification script. No claim is made that these component counts are minimal.

## Odd $n \geqslant 5$: Direct Geometric Construction

### 1. Concentric Regular $2n$-Gon Decomposition

Draw a regular $2n$-gon of circumradius $3$ centered at $O$. On every second edge, complete the rhombus of side length $3$ determined by $O$ and the two endpoints of that edge. The $n$ newly created outer vertices form the target regular $n$-gon $P_n$.

Connecting $O$ to every vertex of the regular $2n$-gon partitions $P_n$ into $4n$ symmetric regions, all with legs of length $3$: the $2n$ inner isosceles triangles inside the $2n$-gon, the $n$ outer congruent isosceles triangles completing the alternating rhombi, and the $n$ outer isosceles trapezoids filling the gaps between consecutive outer triangles. The symmetry axis of every one of these $4n$ regions is also a symmetry axis of $P_n$.

### 2. Leg Trisection and Sliding

<p align="center">
  <img src="odd-slide.en.svg" width="840" alt="Trisecting the legs of an isosceles triangle and an isosceles trapezoid to match opposite ends.">
</p>

In each isosceles triangle or isosceles trapezoid, trisect both legs into three segments of length $1$ by lines parallel to the bases, forming a narrow end, a middle layer, and a wide end. Bisect both ends along the region's symmetry axis. Translating one half of the wide end inward by $1$ along its adjacent leg and translating the opposite half of the narrow end outward by $1$ along the other leg partitions the middle layer without overlap.

To check this directly, denote the unit narrow-to-wide leg vectors by $v_A$ and $v_B$, and write the midline point at leg parameter $t \in [0, 3]$ as $m(t) = m(0) + t(v_A + v_B)/2$. Over the middle band $s \in [1, 2]$, the shifted inner boundary of the wide half is $m(s + 1) - v_A$ while that of the narrow half is $m(s - 1) + v_B$. The identity

$$
m(s + 1) - v_A = m(s - 1) + v_B
$$

shows that both pieces meet along the same straight segment parallel to the midline. Reversing these two translations splits the middle layer into two cells with unit translation arrows: one pointing along $+v_A$ onto half of the wide end and one pointing along $-v_B$ onto half of the narrow end. Reflection across the region's symmetry axis sends these two translated halves onto the remaining halves of both ends.

### 3. Radius Parity and Merging into Four Polygons

<p align="center">
  <a href="../pentagon-15/pentagon-15.svg"><img src="odd-pentagon.en.svg" width="880" alt="Geometric construction of the fifteen-part regular pentagon in three steps."></a>
</p>

Number the $2n$ unit radii of the regular $2n$-gon consecutively as $u_0, u_1, \dots, u_{2n-1}$. In every one of the $4n$ regions, the two legs are parallel to one even-indexed radius and one odd-indexed radius: consecutive radii $u_k$ and $u_{k+1}$ for each inner triangle, opposite radii $-u_{2j}$ and $-u_{2j-1}$ for each outer triangle, and $u_{2j-1}$ and $u_{2j+2}$ for each outer trapezoid.

Because $n$ is odd, reversing an odd-indexed radius yields $-u_{2m+1} = u_{2m+1+n}$, which is an even-indexed radius. Hence every region admits a unique left-right orientation in which the wide-end arrow follows its even-indexed leg positively and the narrow-end arrow follows its odd-indexed leg negatively. All $8n$ arrows across the polygon therefore point along the $n$ even-indexed directions $u_0, u_2, \dots, u_{2n-2}$.

Collect all cells whose arrow equals $u_0$ into a prototype $X$. By $n$-fold rotational symmetry, the prototype $X$ consists of $8$ convex cells. Applying the $n$ rotations of $P_n$ to $X$ tiles the middle layer of every region, and applying them to $X + u_0$ covers one half of every wide and narrow end. Because every region's symmetry axis belongs to the symmetry group of $P_n$ and all $n$ reflections of $P_n$ are generated from a single reflection $S$ by the $n$ rotations, rotating $S(X + u_0)$ covers all remaining mirror halves and yields all $3n$ congruent parts.

There are exactly $4$ internal shared legs of length $3$ parallel to $u_0$, and the two regions adjacent to each shared leg each contribute one cell of $X$ meeting along its middle third of length $1$:
1. Along the inner radius $[0, 3u_0]$, both adjacent inner triangles send their wide half along $+u_0$, merging two quadrilaterals along $[u_0, 2u_0]$ into a hexagon.
2. Along the opposite inner radius $[0, -3u_0]$, both adjacent inner triangles send their narrow half along $-(-u_0) = +u_0$, merging two triangles along $[-2u_0, -u_0]$ into a quadrilateral.
3. Along the outer shared leg pointing in $+u_0$ from the $2n$-gon to a vertex of $P_n$, the adjacent trapezoid sends a quadrilateral toward its wide end while the adjacent outer triangle sends a triangle toward its apex, merging into a pentagon.
4. Along the opposite outer shared leg pointing in $-u_0$, the outer triangle sends a quadrilateral toward its wide base while the trapezoid sends a quadrilateral toward its positive-width narrow base, merging into a hexagon.

These four shared seams are strictly separated and have non-collinear adjacent boundary edges at every endpoint. Thus $X$ consists of $4$ pairwise disjoint simple closed polygons with $6, 4, 5, 6$ vertices respectively, totaling $21$ vertices.

## Even $n \geqslant 4$: Two Convex Pieces

<p align="center">
  <a href="decagon-30.svg"><img src="even-decagon.en.svg" width="880" alt="Regular decagon in thirty congruent parts with prototype P and its three orbits."></a>
</p>

Identify the plane with $\mathbb{C}$, and define $r := \mathrm{e}^{2\pi\mathrm{i}/n}$ together with $M := (1 + r)/2$. Take the regular $n$-gon $P_n$ with vertices $3r^j$ for $0 \leqslant j < n$. Define the right triangle $T := \mathrm{conv}(0, 1, \bar M)$, the right trapezoid $Q := \mathrm{conv}(2, 3, 3M, 2M)$, and the prototype

$$
P := T \cup (-Q).
$$

Because $\bar M$ lies on the circle with diameter $[0, 1]$ and $M$ is orthogonal to $M - 1$, the triangle $T$ has a right angle at $\bar M$ while the trapezoid $Q$ has right angles at $2M$ and $3M$. Moreover, every point of $T$ satisfies $\mathrm{Re}\, z \geqslant 0$ whereas every point of $-Q$ satisfies $\mathrm{Re}\, z \leqslant -(1 + \cos(2\pi/n)) \leqslant -1$. Hence $T$ and $-Q$ are strictly disjoint closed convex polygons with $7$ vertices in total.

Take the $3n$ congruent copies

$$
r^j P, \qquad r^j \bar P, \qquad r^j(P + 1), \qquad 0 \leqslant j < n.
$$

Trisecting every radius of $P_n$ divides the polygon into inner, middle, and outer concentric layers.

Because $n$ is even, the half-turn $-1 = r^{n/2}$ belongs to $\langle r \rangle$. Therefore the first two families $\{r^j P\}$ and $\{r^j \bar P\}$ place $2n$ congruent right triangles on the inner layer and $2n$ congruent right trapezoids on the outer layer, tiling both layers completely.

The third prototype is $P + 1 = (T + 1) \cup (1 - Q)$. Rotating $T + 1$ by $r$ and rotating $1 - Q$ by $-1 = r^{n/2}$ gives the two convex polygons

$$
r(T + 1) = \mathrm{conv}(r, 2r, r + M), \qquad Q - 1 = \mathrm{conv}(1, 2, 3M - 1, 2M - 1).
$$

From $2M = 1 + r$ it follows directly that $2M - 1 = r$ and $3M - 1 = r + M = (1 + 3r)/2$, which lies three quarters of the way along the segment $[2, 2r]$. Thus $Q - 1$ and $r(T + 1)$ meet along the common diagonal $[r, r + M]$ and partition the fundamental middle trapezoid $\mathrm{conv}(1, 2, 2r, r)$. Applying all $n$ rotations $r^j$ tiles the entire middle layer.

For even-sided regular polygons, [4454aa's three-cell board construction](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md) handles both the $6m$-part dissection of regular $2m$-gons using $54$ triangles per part and the $6m$-part dissection of regular $4m$-gons using $108$ triangles per part. The radial-layer construction above is specialized to the $3n$-part family and reduces each part to $2$ convex polygons with $7$ vertices.

## Exact Coordinates and Symbolic Verification

The script [verify.py](verify.py) runs with Python 3 standard library only via `python3 verify.py` and proves oriented boundary cancellation symbolically in integer Laurent polynomial rings without fixing $n$.

For odd $n \geqslant 5$, introduce the parameters

$$
\theta := \frac{\pi}{n}, \qquad r := \mathrm{e}^{\mathrm{i}\theta}, \qquad w := -r, \qquad \rho := r^2, \qquad L := \frac{3}{1 + 2\cos\theta}.
$$

Taking vertices $3(1 + r^{-1})\rho^j$ for $P_n$, the $3n$ copies are $\rho^j X$ together with $\rho^j(X + 1)$ and $-\rho^j(\bar X + 1)$. With $A := (s + 1)/2$ and $B := (s - 1)/2$, denote by $[F(s, u)]_{a(s)}$ the closed convex cell swept out over $1 \leqslant s \leqslant 2$ and $0 \leqslant u \leqslant a(s)$. The four merged polygons of $X$ are given row by row below:

| Piece | First cell | Second cell |
|---|---|---|
| $X_1$ | $[s + (r - 1)u]_A$ | $[s + (\bar r - 1)u]_A$ |
| $X_2$ | $[-s + (1 - r)u]_B$ | $[-s + (1 - \bar r)u]_B$ |
| $X_3$ | $[3\bar r + s + (\bar r^3 - 1)u]_{A + L/2}$ | $[3\bar r + 3 - s + (1 - \bar r)u]_B$ |
| $X_4$ | $[-3r - s + (1 - r^3)u]_{B + L/2}$ | $[-3r - 3 + s + (r - 1)u]_A$ |

Doubling all coordinates and eliminating $L$ via $L(r^{\pm 3} - 1) = 3r^{\pm 1}(r^{\pm 1} - 1)$ places every vertex in $\mathbb{Z}[w, w^{-1}]$. The script verifies that all $74$ formal boundary jump orbits in the odd case and all $20$ formal boundary jump orbits in $\mathbb{Z}[r, r^{-1}]$ for the even case vanish identically, while deleting any cell or changing the translation produces nonzero residuals. By the winding-number criterion, both families tile $P_n$ with pairwise disjoint interiors for every admissible $n$.
