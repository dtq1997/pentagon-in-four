<div align="center">

# Regular Polygons Can Be Divided into Four Congruent Parts

[中文](README.zh-CN.md)

<p>
  <a href="pentagon.en.svg"><img src="pentagon.webp" width="640" alt="A regular pentagon partitioned into four congruent parts whose pieces move together under rotation and reflection. Click to view the four-corner relation diagram."></a>
</p>

</div>

Each part may be disconnected, but its pieces must move together as a whole. Reflections are allowed.

In 2016, [Mikhail Patrakeev](https://doi.org/10.4169/amer.math.monthly.124.6.547) divided an equilateral triangle into five congruent parts. [Andrey Garkavy](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) bisected each part to obtain ten. [Pavel Guzenko](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) found a construction for fifteen parts and derived one for thirty.

[Fedor Kuyanov](https://kvantik.com/issue/pdf/2025-05.pdf#page=10) gave a construction for dividing a regular hexagon into any even number of congruent parts. In 2024, he used a [SAT solver](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing) to find constructions for five and seven.

The accompanying Lean code proves that [a regular *n*-gon can be divided into three congruent parts if and only if *n* = 4 or *n* is a multiple of 3](RegularPolygon/Three.lean), and nonconstructively proves that [every regular polygon can be divided into four congruent parts](RegularPolygon/Four.lean).

This repository also provides explicit constructions for dividing a regular [pentagon](pentagon.en.svg), [heptagon](heptagon/heptagon.en.svg), and [nonagon](nonagon/nonagon.en.svg) into four congruent parts and for [dividing a regular dodecagon into nine congruent parts](dodecagon/dodecagon.en.svg).

<p align="center">
  <a href="dodecagon/dodecagon.en.svg"><img src="dodecagon/dodecagon.gif" width="344" alt="Rotations and reflections show that the nine parts of the regular dodecagon are congruent."></a>
</p>
