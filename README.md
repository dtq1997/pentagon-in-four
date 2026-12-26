<div align="center">

# Congruent Dissections of Regular Polygons

[中文](README.zh-CN.md)

<p>
  <a href="pentagon.en.svg"><img src="pentagon.webp" width="640" alt="A regular pentagon partitioned into four congruent parts whose pieces move together under rotation and reflection. Click to view the four-corner relation diagram."></a>
  <br>
  <sub>A regular pentagon in four congruent parts</sub>
</p>

</div>

This repository collects results on dissecting regular polygons into congruent parts. Here a dissection divides a regular polygon into parts with pairwise disjoint interiors, where each part is a finite union of polygons and all parts are mutually congruent as subsets of the plane under isometries, with reflections allowed. We also allow each part to be disconnected.

When each part is required to be connected, or even further restricted in shape, congruent dissections of regular polygons face strong geometric restrictions. For an equilateral triangle dissected into congruent triangles, [Beeson](https://arxiv.org/abs/1812.07014) proved in 2018 that the number of tiles cannot be any prime greater than $3$. In 2020, [Laczkovich](https://doi.org/10.1007/s00454-019-00143-5) proved that for a square-free integer $k \gt 3$, there exists a positive integer $t$ such that an equilateral triangle can be tiled by $kt^2$ congruent triangles if and only if at least one of the elliptic curves $y^2 = x(x - k)(x + 3k)$ and $y^2 = x(x + k)(x - 3k)$ has positive rank, ruling out all primes $p \equiv 7 \pmod{24}$. Under the weak BSD conjecture, every square-free integer outside the five residue classes $1, 2, 3, 7, 14 \pmod{24}$ satisfies this condition, while those five classes are discussed in the 2001 work of [Yoshida](https://doi.org/10.2206/kyushujm.55.387). For a square, [Maltby](https://doi.org/10.1016/0097-3165%2894%2990049-3) proved in 1994 that any dissection into three congruent parts homeomorphic to a closed disc must consist of rectangles. In 2016, [Yuan, C. T. Zamfirescu, and T. I. Zamfirescu](https://doi.org/10.1016/j.disc.2015.08.009) proved the same for five congruent convex polygons, and [Maldonado and Roldán-Pensado](https://doi.org/10.1016/j.disc.2022.112800) extended this in 2022 to seven and nine parts. For a general regular $n$-gon with $n = 3$ or $n \geqslant 5$, [Basit and Lángi](https://arxiv.org/abs/2109.14264) proved in 2024 that a dissection into three congruent parts homeomorphic to a closed disc exists only when $n$ is a multiple of $3$, and the three parts must be cyclically permuted by a $120^\circ$ rotation about the center. Dropping connectedness leads to a much richer picture, although for trisection in the sense considered here only the trivial cases remain possible.

For the general problem allowing disconnected parts, prior published results have focused mainly on the equilateral triangle and the regular hexagon. In 2016, Mikhail Patrakeev constructed a dissection of an equilateral triangle into five congruent parts in [*Kvantik*](https://kvantik.com/issue/pdf/2016-05.pdf#page=9), published formally in [*The American Mathematical Monthly*](https://doi.org/10.4169/amer.math.monthly.124.6.547) in 2017, asking whether five can be replaced by an arbitrary positive integer or achieved with connected open sets. [Andrey Garkavy](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) then bisected each part to obtain ten, and [Pavel Guzenko](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) found a construction for fifteen parts and derived one for thirty. For the regular hexagon, beyond the elementary dissections into multiples of three, [Fedor Kuyanov](https://kvantik.com/issue/pdf/2025-05.pdf#page=10) gave a construction into any even number of disconnected congruent parts, and in 2024 used a [SAT solver](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing) to find constructions for five and seven.

The accompanying Lean code proves:

1. [A regular $`n`$-gon can be divided into three congruent parts if and only if $`n = 4`$ or $`n`$ is a multiple of $`3`$.](RegularPolygon/Three.lean)
2. [Every regular polygon can be divided into four congruent parts](RegularPolygon/Four.lean) (nonconstructively).

This repository also provides explicit constructions for:

1. Dividing a regular [pentagon](pentagon.en.svg), [heptagon](heptagon/heptagon.en.svg), and [nonagon](nonagon/nonagon.en.svg) into four congruent parts.
2. [Dividing a regular dodecagon into nine congruent parts](dodecagon/README.md).
3. [Dividing a regular octagon into six congruent parts](octagon/README.md).
