<div align="center">

# 正多边形能被分成四个全等的部分

[English](README.md)

<p>
  <a href="pentagon.zh-CN.svg"><img src="pentagon.webp" width="640" alt="正五边形分成四份全等的图形, 同色小块整体经旋转和翻面与其余三色逐一重合, 点击查看四角对称与旋转关系图."></a>
</p>

</div>

每一份可以不连通, 但其中的所有小块必须整体移动, 允许翻面.

2016 年, [Mikhail Patrakeev](https://doi.org/10.4169/amer.math.monthly.124.6.547) 实现了正三角形的全等五等分. [Andrey Garkavy](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) 将每份一分为二, 得到十等分. [Pavel Guzenko](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) 找到了十五等分的构造, 并由此得到三十等分.

[Fedor Kuyanov](https://kvantik.com/issue/pdf/2025-05.pdf#page=10) 给出了将正六边形分成任意偶数个全等部分的构造. 2024 年, 他利用 [SAT 求解器](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing) 找到了五等分与七等分的构造.

附带的 Lean 代码证明了[正 *n* 边形能被三等分当且仅当 *n* = 4 或 *n* 是 3 的倍数](RegularPolygon/Three.lean), 同时非构造性地证明了[任意正多边形都能四等分](RegularPolygon/Four.lean).

本仓库还提供了[正五边形](pentagon.zh-CN.svg), [正七边形](heptagon/heptagon.zh-CN.svg), [正九边形](nonagon/nonagon.zh-CN.svg)的具体四等分构造, 以及[正十二边形的九等分构造](dodecagon/dodecagon.zh-CN.svg).

<p align="center">
  <a href="dodecagon/dodecagon.zh-CN.svg"><img src="dodecagon/dodecagon.gif" width="344" alt="通过旋转和翻面, 可以看出正十二边形的九个部分彼此全等."></a>
</p>
