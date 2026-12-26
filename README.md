<div align="center">

# Congruent Dissections of Polygons

[中文](README.zh-CN.md)

<p>
  <a href="pentagon.en.svg"><img src="pentagon.webp" width="640" alt="A regular pentagon partitioned into four congruent parts whose pieces move together under rotation and reflection. Click to view the four-corner relation diagram."></a>
  <br>
  <sub>A regular pentagon in four congruent parts</sub>
</p>

</div>

This repository collects results on dissecting polygons into congruent parts. Here a dissection divides a polygon into parts with pairwise disjoint interiors, where each part is a finite union of polygons and all parts are mutually congruent as subsets of the plane under isometries, with reflections allowed. We also allow each part to be disconnected.

Regular polygons first admit several families of elementary dissections. For a regular $n$-gon, connecting the center to the vertices and edge midpoints divides it into $2n$ congruent right triangles, so merging consecutive blocks of $2n/k$ triangles yields a $k$-part dissection for any $k \mid 2n$. For a regular $2m$-gon, a rhombus decomposition also yields a $km$-part dissection for every $k$. For an equilateral triangle, $kt^2$-part dissections follow immediately for $k \in \{1, 2, 3, 6\}$. For a square, a $k$-part dissection is immediate for every $k$.

When each part is required to be connected, or even further restricted in shape, congruent dissections of regular polygons face strong geometric restrictions. For an equilateral triangle dissected into congruent triangles, [Beeson](https://arxiv.org/abs/1812.07014) proved in 2018 that the number of tiles cannot be any prime greater than $3$. In 2020, [Laczkovich](https://doi.org/10.1007/s00454-019-00143-5) proved that for a square-free integer $k \gt 3$, there exists a positive integer $t$ such that an equilateral triangle can be tiled by $kt^2$ congruent triangles if and only if at least one of the elliptic curves $y^2 = x(x - k)(x + 3k)$ and $y^2 = x(x + k)(x - 3k)$ has positive rank, ruling out all primes $p \equiv 7 \pmod{24}$. Under the weak BSD conjecture, every square-free integer outside the five residue classes $1, 2, 3, 7, 14 \pmod{24}$ satisfies this condition, while those five classes are discussed in the 2001 work of [Yoshida](https://doi.org/10.2206/kyushujm.55.387). For a square, [Maltby](https://doi.org/10.1016/0097-3165%2894%2990049-3) proved in 1994 that any dissection into three congruent parts homeomorphic to a closed disc must consist of rectangles. In 2016, [Yuan, C. T. Zamfirescu, and T. I. Zamfirescu](https://doi.org/10.1016/j.disc.2015.08.009) proved the same for five congruent convex polygons, and [Maldonado and Roldán-Pensado](https://doi.org/10.1016/j.disc.2022.112800) extended this in 2022 to seven and nine parts. For a general regular $n$-gon with $n = 3$ or $n \geqslant 5$, [Basit and Lángi](https://arxiv.org/abs/2109.14264) proved in 2024 that a dissection into three congruent parts homeomorphic to a closed disc exists only when $n$ is a multiple of $3$, and the three parts must be cyclically permuted by a $120^\circ$ rotation about the center. Dropping connectedness leads to a much richer picture, although for trisection in the sense considered here only the trivial cases remain possible.

For the general problem allowing disconnected parts, prior to December 2026 published results had focused mainly on the equilateral triangle and the regular hexagon. In 2016, Mikhail Patrakeev constructed a dissection of an equilateral triangle into $5$ congruent parts in [*Kvantik*](https://kvantik.com/issue/pdf/2016-05.pdf#page=9), published formally in [*The American Mathematical Monthly*](https://doi.org/10.4169/amer.math.monthly.124.6.547) in 2017, asking whether $5$ can be replaced by an arbitrary positive integer or achieved with connected open sets. In 2020, [*Kvantik*](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) published Andrey Garkavy's bisection into $10$ parts along with Pavel Guzenko's constructions for $15$ and $30$ parts. Thus an equilateral triangle can be dissected into $kt^2$ parts for every $k \in \{1, 2, 3, 5, 6, 10, 15, 30\}$. For the regular hexagon, Fedor Kuyanov used a [SAT solver](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing) in 2024 to find constructions for $5$ and $7$ parts, and published them in [*Kvantik*](https://kvantik.com/issue/pdf/2025-05.pdf#page=10) in 2025 together with a disconnected construction into $2k$ congruent parts. Thus a regular hexagon can be dissected into $k$ parts for $k = 1, 5, 7$ and every multiple of $2$ or $3$. In December 2026, Fedor Kuyanov shared further developments and new constructions for general regular polygons on [Facebook](https://www.facebook.com/share/p/14yryF6RaSr/).

## Lean Formalizations

The accompanying Lean code proves the following results:

**[Proposition 1](RegularPolygon/Three.lean).** A regular $n$-gon can be divided into $3$ congruent parts if and only if $n = 4$ or $n$ is a multiple of $3$.

**[Proposition 2](RegularPolygon/Four.lean).** Every regular polygon can be divided into $4$ congruent parts.

*Remark.* The proof of Proposition 2 is nonconstructive and draws on techniques introduced by [Laczkovich](https://doi.org/10.1515/crll.1990.404.77) in 1990 and subsequent work on circle squaring. Once the isometries between the four parts are fixed, the problem reduces to finding a spanning subgraph of an infinite graph in which every vertex has degree $1$, with each such subgraph corresponding to a dissection.

## Explicit Constructions

This repository also provides explicit constructions for:

1. Dividing a regular [pentagon](pentagon.en.svg), [heptagon](heptagon/heptagon.en.svg), and [nonagon](nonagon/nonagon.en.svg) into four congruent parts.
2. [Dividing a regular dodecagon into nine congruent parts](dodecagon/README.md).
3. [Dividing a regular octagon into six congruent parts](octagon/README.md).

## References

1. M. Laczkovich, *Equidecomposability and discrepancy; a solution of Tarski's circle-squaring problem*, Journal für die reine und angewandte Mathematik 404, 1990, 77–117. [DOI](https://doi.org/10.1515/crll.1990.404.77)
2. S. J. Maltby, *Trisecting a rectangle*, Journal of Combinatorial Theory, Series A 66, 1994, 40–52. [DOI](https://doi.org/10.1016/0097-3165%2894%2990049-3)
3. S. Yoshida, *Some variants of the congruent number problem I*, Kyushu Journal of Mathematics 55, 2001, 387–404. [DOI](https://doi.org/10.2206/kyushujm.55.387)
4. L. Yuan, C. T. Zamfirescu, T. I. Zamfirescu, *Dissecting the square into five congruent parts*, Discrete Mathematics 339, 2016, 288–298. [DOI](https://doi.org/10.1016/j.disc.2015.08.009)
5. M. Patrakeev, *Как разрезать равносторонний треугольник на 5 равных частей?*, Kvantik 2016 No. 5, 7. [PDF](https://kvantik.com/issue/pdf/2016-05.pdf#page=9)
6. M. A. Patrakeev, *Dissection of an equilateral triangle into five congruent open sets*, The American Mathematical Monthly 124, 2017, 547. [DOI](https://doi.org/10.4169/amer.math.monthly.124.6.547)
7. Ł. Grabowski, A. Máthé, O. Pikhurko, *Measurable circle squaring*, Annals of Mathematics 185, 2017, 671–710. [DOI](https://doi.org/10.4007/annals.2017.185.2.6)
8. M. Beeson, *Tiling an equilateral triangle*, 2018. [arXiv:1812.07014](https://arxiv.org/abs/1812.07014)
9. M. Laczkovich, *Rational points of some elliptic curves related to the tilings of the equilateral triangle*, Discrete & Computational Geometry 64, 2020, 985–994. [DOI](https://doi.org/10.1007/s00454-019-00143-5)
10. *Разрезаем равносторонний треугольник*, Kvantik 2020 No. 8, 28. [PDF](https://kvantik.com/issue/pdf/2020-08.pdf#page=30)
11. G. L. Maldonado, E. Roldán-Pensado, *Dissecting the square into seven or nine congruent parts*, Discrete Mathematics 345, 2022, 112800. [DOI](https://doi.org/10.1016/j.disc.2022.112800)
12. B. Basit, Z. Lángi, *On monohedral tilings of a regular polygon*, Aequationes mathematicae 98, 2024, 535–555. [DOI](https://doi.org/10.1007/s00010-023-00973-y) · [arXiv:2109.14264](https://arxiv.org/abs/2109.14264)
13. F. Kuyanov, *mathpuz-solver: shape-dividing*, 2024. [GitHub](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing)
14. F. Kuyanov, *Делим правильный шестиугольник на равные части*, Kvantik 2025 No. 5, 8–9. [PDF](https://kvantik.com/issue/pdf/2025-05.pdf#page=10)
15. F. Kuyanov, Facebook post on dissecting regular polygons into congruent parts, December 2026. [Link](https://www.facebook.com/share/p/14yryF6RaSr/)
