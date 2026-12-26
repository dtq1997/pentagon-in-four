<div align="center">

# Dividing a Regular $n$-Gon into $3n$ Congruent Parts

[中文](README.zh-CN.md) · [Single-Part Figure](../pentagon-15/pentagon-15-focus.svg) · [Symbolic Verification Script](verify.py)

<p>
  <a href="../pentagon-15/pentagon-15.svg"><img src="../pentagon-15/pentagon-15.svg" width="520" alt="A regular pentagon dissected into fifteen congruent parts, each consisting of four pairwise disjoint simple closed polygons."></a>
  <br>
  <sub>A regular pentagon in fifteen congruent parts</sub>
</p>

</div>

**Proposition.** Every regular $n$-gon with $n \geqslant 3$ can be dissected into $3n$ congruent parts. Each part is a finite union of closed polygons with pairwise disjoint interiors across parts, and all parts are congruent under planar isometries allowing reflections. When $n \geqslant 5$ is odd, each part can be chosen as the union of four pairwise disjoint simple closed polygons with $6, 4, 5, 6$ vertices respectively, giving $21$ vertices in total independently of $n$.

## Explicit Construction for Odd $n \geqslant 5$

Identify the plane with $\mathbb{C}$ and introduce the parameters

$$
\theta := \frac{\pi}{n}, \qquad r := \mathrm{e}^{\mathrm{i}\theta}, \qquad \rho := r^2, \qquad L := \frac{3}{1 + 2\cos\theta}.
$$

Consider the regular $n$-gon $P_n$ with vertices $3(1 + r^{-1})\rho^j$ for $0 \leqslant j < n$. We construct a compact set $X \subset \mathbb{C}$ whose $3n$ isometric images

$$
\rho^j X, \qquad \rho^j(X + 1), \qquad -\rho^j(\bar X + 1), \qquad 0 \leqslant j < n,
$$

tile $P_n$.

With $A := (s + 1)/2$ and $B := (s - 1)/2$, denote by $[F(s, u)]_{a(s)}$ the closed convex polygon swept out by $F(s, u)$ over $1 \leqslant s \leqslant 2$ and $0 \leqslant u \leqslant a(s)$. Define $X := X_1 \cup X_2 \cup X_3 \cup X_4$, where each piece $X_i$ is the union of the two convex cells in the $i$-th row below:

| Piece | First cell | Second cell |
|---|---|---|
| $X_1$ | $[s + (r - 1)u]_A$ | $[s + (\bar r - 1)u]_A$ |
| $X_2$ | $[-s + (1 - r)u]_B$ | $[-s + (1 - \bar r)u]_B$ |
| $X_3$ | $[3\bar r + s + (\bar r^3 - 1)u]_{A + L/2}$ | $[3\bar r + 3 - s + (1 - \bar r)u]_B$ |
| $X_4$ | $[-3r - s + (1 - r^3)u]_{B + L/2}$ | $[-3r - 3 + s + (r - 1)u]_A$ |

## Connected Components and Vertex Count

For odd $n \geqslant 5$, the angle $\theta$ satisfies $0 < \theta \leqslant \pi / 5$. With $c := \cos\theta$ and $d := \sin\theta$, we have $c \geqslant \cos(\pi/5) > 3/4$ and $d > 0$, which yields $L = 3 / (1 + 2c) < 6/5$. We also have $\cos 3\theta \geqslant \cos(3\pi/5) > -1/2$ and $\sin 3\theta > 0$.

We first show that the closures of $X_1, X_2, X_3, X_4$ are pairwise disjoint. Over $1 \leqslant s \leqslant 2$, the upper bounds satisfy $1 \leqslant A \leqslant 3/2$ and $0 \leqslant B \leqslant 1/2$. The real part satisfies $\operatorname{Re} \geqslant s - (1 - c)A > 0$ on $X_1$ and $\operatorname{Re} \leqslant -s + (1 - c)B < 0$ on $X_2$. On the first cell of $X_3$, the real part satisfies

$$
\operatorname{Re} \geqslant 3c + s - (1 - \cos 3\theta)(A + L/2) > \frac{9}{4} + s - \frac{3}{2}\left(\frac{s + 1}{2} + \frac{3}{5}\right) = \frac{s}{4} + \frac{3}{5} > 0,
$$

while the second cell of $X_3$ has real part $3c + (3 - s) + (1 - c)u > 0$. Similarly, on the first cell of $X_4$,

$$
\operatorname{Re} \leqslant -3c - s + (1 - \cos 3\theta)(B + L/2) < -\frac{9}{4} - s + \frac{3}{2}\left(\frac{s - 1}{2} + \frac{3}{5}\right) = -\frac{s}{4} - \frac{21}{10} < 0,
$$

while the second cell of $X_4$ has real part $-3c - (3 - s) - (1 - c)u < 0$. Hence $X_1 \cup X_3$ lies in the open right half-plane and $X_2 \cup X_4$ lies in the open left half-plane. For the imaginary parts, every point of $X_1$ satisfies $\operatorname{Im} \geqslant -3d/2$, whereas the two cells of $X_3$ satisfy $\operatorname{Im} \leqslant -3d$ and $\operatorname{Im} \leqslant -3d + dB \leqslant -5d/2$. Likewise, every point of $X_2$ satisfies $\operatorname{Im} \geqslant -d/2$, whereas the two cells of $X_4$ satisfy $\operatorname{Im} \leqslant -3d$ and $\operatorname{Im} \leqslant -3d + dA \leqslant -3d/2$. Thus $X_1, X_2, X_3, X_4$ are pairwise disjoint closed sets.

Within each piece $X_i$, the two convex cells share the unit horizontal segment given by $u = 0$ and lie on opposite sides of its supporting line, so their union is a simple closed polygon. Evaluating the upper bounds of $u$ at $s = 1$ and $s = 2$ shows that $X_1$ and $X_4$ each merge two quadrilaterals, while $X_2$ merges two triangles and $X_3$ merges a quadrilateral with a triangle. Checking the direction ratios at every shared endpoint rules out collinearity of adjacent boundary edges:
- In $X_1$, the edge directions at both shared endpoints are $r - 1$ and $\bar r - 1$, whose ratio $-r$ is non-real.
- In $X_2$, the edge directions at $-2$ are $1 - r$ and $1 - \bar r$ with ratio $-r$. At $-1$, the edge directions are $-(1 + r)$ and $-(1 + \bar r)$ with ratio $r$. Both ratios are non-real.
- In $X_3$, the edge directions at $3\bar r + 1$ are $\bar r^3 - 1$ and $1 - \bar r$ with non-real ratio $-(1 + \bar r + \bar r^2)$. At $3\bar r + 2$, the edge directions are $\bar r^3 - 1$ and $-(1 + \bar r)$, whose ratio has positive imaginary part $\sin(3\theta/2)\cos\theta / \cos(\theta/2)$.
- In $X_4$, the edge directions at both shared endpoints are $1 - r^3$ and $r - 1$, whose ratio $-(1 + r + r^2)$ is non-real.

Merging two convex polygons along one full edge without creating straight angles reduces the total vertex count by $2$. Therefore $X_1, X_2, X_3, X_4$ have $6, 4, 5, 6$ vertices respectively, giving $21$ vertices in total.

## Oriented Boundary Cancellation and Tiling

Define $w := -r$. Because $n \geqslant 5$ is odd, we have $w^n = (-1)^n \mathrm{e}^{\mathrm{i}\pi} = 1$, so $w$ generates the same cyclic group $\langle w \rangle = \langle \rho \rangle$ of order $n$. Since $-1 = w^{-1} r$, the third family $\{-\rho^j(\bar X + 1) : 0 \leqslant j < n\}$ coincides with $\{\rho^j r(\bar X + 1) : 0 \leqslant j < n\}$. The counterclockwise boundary of $P_n$ is the $\langle w \rangle$-orbit of the single directed edge from $3r(1 + r)$ to $3r^3(1 + r)$.

Doubling all coordinates and substituting the identity

$$
L(r^{\pm 3} - 1) = \frac{3(r^{\pm 3} - 1)}{1 + r + r^{-1}} = 3r^{\pm 1}(r^{\pm 1} - 1)
$$

eliminates $L$ and expresses every vertex of the eight cells, their translated and reflected copies, and the outer edge as an element of the integer Laurent polynomial ring $\mathbb{Z}[w, w^{-1}]$. Orient each convex cell counterclockwise, reverse orientation under the reflection $z \mapsto r\bar z$, and assign weight $-1$ to the outer boundary of $P_n$.

Every directed edge $p \to q$ in this family has edge vector $d(w) := q(w) - p(w)$ satisfying $d(w) = \sigma w^k d(w^{-1})$ in $\mathbb{Z}[w, w^{-1}]$ for some $\sigma \in \{1, -1\}$ and $k \in \mathbb{Z}$. Evaluated at $w = -r$, the quotient $d / \bar d = \sigma w^k$ uniquely determines the direction of the undirected supporting line. Regarded as a $1$-chain on that line with either fixed orientation, the directed segment $p \to q$ contributes a jump of $+1$ at $p$ and $-1$ at $q$. Under multiplication by $w^j$, the triple $(p, \sigma, k)$ maps to $(w^j p, \sigma, k + 2j)$:
- When $p \neq 0$ has lowest Laurent degree $a$, shifting the entire orbit to $(w^{-a} p, \sigma, k - 2a)$ preserves the total jump sum over $\langle w \rangle$.
- When $p = 0$, the integer $2$ is invertible modulo the odd integer $n$, so $k + 2j$ runs through all residue classes modulo $n$ and the orbit class depends only on $\sigma$.

The script [verify.py](verify.py) performs this exact orbit aggregation in $\mathbb{Z}[w, w^{-1}]$ and confirms that every formal endpoint jump coefficient vanishes identically, independently of $n$. Any accidental coincidence of distinct formal polynomials at a specific $n$ still sums zero contributions to zero. Accumulating jumps from infinity along each supporting line shows that the oriented boundaries of all $3n$ copies sum to the counterclockwise boundary of $P_n$. Taking winding numbers implies that every point outside the finite union of boundary segments lies in the interior of exactly one copy inside $P_n$ and in no copy outside $P_n$. Since each copy and $P_n$ are the closures of their interiors, the $3n$ copies have pairwise disjoint interiors and their union is $P_n$.

## Equilateral Triangle and Even-Sided Polygons

When $n = 3$, dividing the equilateral triangle by lines parallel to its sides produces $9$ congruent equilateral triangles.

When $n = 2a$ is even with $a \geqslant 2$, define $\theta := \pi / (2a)$ together with $c := \cos\theta$ and $s := \sin\theta$. Rotate and scale $P_{2a}$ so that its center lies at $O = (0, 0)$ with one vertex at $(c, s)$ and an adjacent edge midpoint at $(c, 0)$. These three points span a fundamental right triangle $D$. Along the two symmetry rays from $O$, define

$$
P_j := \cos(j\theta)\begin{cases}
(c, s), & j \text{ even},\\
(1, 0), & j \text{ odd},
\end{cases}
\qquad 0 \leqslant j \leqslant a.
$$

Then $P_0 = (c, s)$ is a vertex, the point $P_1 = (c, 0)$ is an edge midpoint, and $P_a = O$ is the center. For each $0 \leqslant j \leqslant a - 2$, cutting $\triangle O P_j P_{j+1}$ along the segment $P_{j+1} P_{j+2}$ splits off the triangle $T_j := \triangle P_j P_{j+1} P_{j+2}$ and leaves $\triangle O P_{j+1} P_{j+2}$, partitioning $D$ into $a - 1$ triangles $T_0, \dots, T_{a-2}$.

Reflect $T_j$ across the ray $O P_j$. Because the angle between the two rays is $\theta$ and $\cos(j\theta) + \cos((j + 2)\theta) = 2c\cos((j + 1)\theta)$, this reflection sends $P_{j+1}$ to $P_j + P_{j+2} - P_{j+1}$. Hence $T_j$ and its reflection combine along the diagonal $P_j P_{j+2}$ into a rhombus $Q_j$. Since each ray $O P_j$ is a symmetry axis of $P_{2a}$, with $R$ denoting counterclockwise rotation by $2\theta$, the $2a$ rotated copies $R^m Q_j$ for $0 \leqslant m < 2a$ tile all $2a$ orientation-preserving and all $2a$ orientation-reversing dihedral images of $T_j$ without interior overlap.

With $U := (0, s)$, the edge vector $P_{j+1} - P_j$ satisfies

$$
P_{j+1} - P_j = \begin{cases}
-R^{-j/2} U, & j \text{ even},\\
R^{(j+1)/2} U, & j \text{ odd},
\end{cases}
\qquad 0 \leqslant j \leqslant a - 2.
$$

Because $R^a = -I$, for each $j$ there exists an integer $k_j$ such that the rotated rhombus $R^{k_j} Q_j$ has one pair of edges equal to $U$. Distinct triangles $T_j$ have pairwise disjoint interiors in $D$, so the union $Y := \bigcup_{j=0}^{a-2} R^{k_j} Q_j$ consists of $a - 1$ rhombi sharing the edge vector $U$ whose $2a$ rotations $R^m Y$ for $0 \leqslant m < 2a$ tile $P_{2a}$. Dividing each rhombus in $Y$ into three congruent strips along $U$ and taking $Y_0$ to be the union of the first strip from each rhombus splits $Y$ into $Y_0$ together with its translates $Y_0 + U/3$ and $Y_0 + 2U/3$. Applying all $2a$ rotations $R^m$ yields a dissection of $P_{2a}$ into $3n$ congruent parts.

An alternative construction for even-sided regular polygons is given in [4454aa's three-cell construction](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md).
