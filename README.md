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

When each part is required to be connected, congruent dissections of regular polygons face strong geometric restrictions. In 1994, [Maltby](https://doi.org/10.1016/0097-3165%2894%2990049-3) proved that any dissection of a square into three congruent parts homeomorphic to a closed disc must consist of rectangles. In 2016, [Yuan, C. T. Zamfirescu, and T. I. Zamfirescu](https://doi.org/10.1016/j.disc.2015.08.009) proved the same for five congruent convex polygons, and in 2022 [Maldonado and Roldán-Pensado](https://doi.org/10.1016/j.disc.2022.112800) extended this to seven and nine parts. For a regular *n*-gon with *n* = 3 or *n* ≥ 5, [Basit and Lángi](https://arxiv.org/abs/2109.14264) proved in their 2024 paper that a dissection into three congruent parts homeomorphic to a closed disc exists only when *n* is a multiple of 3, and the three parts must be cyclically permuted by a 120° rotation about the center. Dropping connectedness leads to a much richer picture, while nontrivial obstructions still remain in cases such as trisection.

For the general problem allowing disconnected parts, prior published results have focused mainly on the equilateral triangle and the regular hexagon. In 2016, Mikhail Patrakeev constructed a dissection of an equilateral triangle into five congruent parts in [*Kvantik*](https://kvantik.com/issue/pdf/2016-05.pdf#page=9), published formally in [*The American Mathematical Monthly*](https://doi.org/10.4169/amer.math.monthly.124.6.547) in 2017, asking whether five can be replaced by an arbitrary positive integer or achieved with connected open sets. [Andrey Garkavy](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) then bisected each part to obtain ten, and [Pavel Guzenko](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) found a construction for fifteen parts and derived one for thirty. For the regular hexagon, beyond the elementary dissections into multiples of three, [Fedor Kuyanov](https://kvantik.com/issue/pdf/2025-05.pdf#page=10) gave a construction into any even number of disconnected congruent parts, and in 2024 used a [SAT solver](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing) to find constructions for five and seven.

The accompanying Lean code proves:

1. [A regular *n*-gon can be divided into three congruent parts if and only if *n* = 4 or *n* is a multiple of 3](RegularPolygon/Three.lean).
2. [Every regular polygon can be divided into four congruent parts](RegularPolygon/Four.lean) (nonconstructively).

This repository also provides explicit constructions for:

1. Dividing a regular [pentagon](pentagon.en.svg), [heptagon](heptagon/heptagon.en.svg), and [nonagon](nonagon/nonagon.en.svg) into four congruent parts.
2. [Dividing a regular dodecagon into nine congruent parts](dodecagon/README.md).
3. [Dividing a regular octagon into six congruent parts](octagon/README.md).
