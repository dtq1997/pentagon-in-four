# A regular pentagon in four congruent parts

[中文](README.zh-CN.md) · [Vector artwork](pentagon.svg) · [Tracing sheet](trace.svg) · [Exact verifier](verify.py)

![Four colors fill a regular pentagon. The corners show the four patterns separately, with matching mirror images on the left and right.](pentagon.png)

Trace any one of the four corner patterns on a transparent sheet. You can match each of the others by moving, rotating or turning over the whole sheet.

A part may be disconnected. **All the fragments of one color move together, with their relative positions fixed.** In this construction, the interior of each part has 27 connected components. Fragments that touch only at a point count separately. This gives an upper bound of 27 on the minimum number per part.

## Try it on paper

Download the [tracing sheet](trace.svg), open it in a browser and print it on one A4 sheet in landscape orientation. The two pentagons have the same scale.

1. Trace the gray pattern, the pentagon outline and the small dot on the right. Lay the tracing over the left pentagon with the top vertices aligned. The pattern covers **turquoise**.
2. Hold the tracing at the dot and turn it 144° counterclockwise. The pattern covers **gold**. The traced outline will move away from the printed outline.
3. Return to the first position. Flip the tracing left to right about the vertical symmetry axis of the printed left pentagon. The pattern covers **coral**.
4. Return to the second position and flip about that same axis. The pattern covers **violet**.

The dot marks the pivot. In the artwork above, the four corner patterns share a common scale and retain their orientations from the central pentagon.

## Exact construction

Place the vertices at $1,\zeta,\zeta^2,\zeta^3,\zeta^4$ on the unit circle, where $\zeta=\mathrm{e}^{2\pi i/5}$. The positive real axis points up in the picture. Set

$$
A=\frac{1+\zeta^2}{4},\qquad
G(z)=A+\zeta^2(z-A),\qquad S(z)=\overline{z}.
$$

The pivot $A$ lies halfway from the center to the midpoint of the diagonal $[1,\zeta^2]$. The map $G$ rotates by 144° counterclockwise about $A$, and $S$ reflects across the real axis. Writing $P$ for the turquoise pattern, the four parts are

$$
P,\qquad G(P),\qquad S(P),\qquad S(G(P)).
$$

The [coordinate table](prototype.txt) specifies $P$. Each line lists one convex polygon in counterclockwise order. Join the last vertex back to the first. Each group of four integers $a,b,c,d$ gives one vertex

$$
\frac{(a+b\tau)+(c+d\tau)\zeta}{8},
\qquad \tau=\frac{\sqrt{5}-1}{2}.
$$

The 62 convex polygons describe a single pattern. Where two cells of the same color share an edge, leave them joined.

## Run the check

Download and unpack the repository. From its root directory, run the following command with a standard Python 3 installation.

```sh
python3 verify.py
```

The [verifier](verify.py) uses $\tau^2=1-\tau$, $\zeta^2=\tau\zeta-1$ and $\overline{\zeta}=\tau-\zeta$ to reduce the calculations and comparisons to integer arithmetic. To test another coordinate table with the same format and motions, run `python3 verify.py other.txt`.

## Why the check proves the claim

The four parts are congruent because a single isometry carries $P$ to each part. Three checks establish that the parts fit together.

- **Containment.** Each vertex of each of the 248 convex cells lies in all five closed half-planes defining the pentagon. Convexity puts the whole cell inside.
- **Disjoint interiors.** For each of the 30,628 pairs of cells, a line containing an edge of one cell places the cells in opposite closed half-planes. They may share boundary points or edges.
- **Coverage.** Summing determinants of successive vertices gives exactly the same total area for the 248 cells as for the pentagon. The union of finitely many closed polygons is closed. A missing point would therefore leave a neighborhood of positive area uncovered inside the pentagon, contradicting the area equality.

Finally, joining same-color cells that share a boundary segment of positive length gives 27 connected components of the interior of each part.
