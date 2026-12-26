<div align="center">

# Congruent Dissections of Regular Polygons

[中文](README.zh-CN.md)

<p>
  <a href="pentagon.en.svg"><img src="pentagon.webp" width="640" alt="A regular pentagon partitioned into four congruent parts whose pieces move together under rotation and reflection. Click to view the four-corner relation diagram."></a>
  <br>
  <sub>A regular pentagon in four congruent parts</sub>
</p>

</div>

Each part may be disconnected, but its pieces must move together as a whole. Reflections are allowed.

In 2016, [Mikhail Patrakeev](https://doi.org/10.4169/amer.math.monthly.124.6.547) divided an equilateral triangle into five congruent parts. [Andrey Garkavy](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) bisected each part to obtain ten. [Pavel Guzenko](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) found a construction for fifteen parts and derived one for thirty.

[Fedor Kuyanov](https://kvantik.com/issue/pdf/2025-05.pdf#page=10) gave a construction for dividing a regular hexagon into any even number of congruent parts. In 2024, he used a [SAT solver](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing) to find constructions for five and seven.

The accompanying Lean code proves:

1. [A regular *n*-gon can be divided into three congruent parts if and only if *n* = 4 or *n* is a multiple of 3](RegularPolygon/Three.lean).
2. [Every regular polygon can be divided into four congruent parts](RegularPolygon/Four.lean) (nonconstructively).

This repository also provides explicit constructions for:

1. Dividing a regular [pentagon](pentagon.en.svg), [heptagon](heptagon/heptagon.en.svg), and [nonagon](nonagon/nonagon.en.svg) into four congruent parts.
2. [Dividing a regular dodecagon into nine congruent parts](dodecagon/README.md).
3. [Dividing a regular octagon into six congruent parts](octagon/README.md).
