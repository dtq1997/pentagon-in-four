<div align="center">

# 正多边形的等分

[English](README.md)

<p>
  <a href="pentagon.zh-CN.svg"><img src="pentagon.webp" width="640" alt="正五边形分成四份全等的图形, 同色小块整体经旋转和翻面与其余三色逐一重合, 点击查看四角对称与旋转关系图."></a>
  <br>
  <sub>正五边形的四等分</sub>
</p>

</div>

本仓库搜集整理与正多边形等分问题相关的结果. 这里的等分指将正多边形划分为若干份, 各份由有限个多边形组成且内部两两不交, 它们作为平面点集在等距变换下各自全等, 其中允许反射. 我们还允许每个等分块不连通.

若要求每份连通, 正多边形的全等分割会受到很强的几何限制. 1994 年, [Maltby](https://doi.org/10.1016/0097-3165%2894%2990049-3) 证明了将正方形分成 3 个同胚于闭圆盘的全等部分时, 每块必为矩形. 2016 年, [Yuan, C. T. Zamfirescu 与 T. I. Zamfirescu](https://doi.org/10.1016/j.disc.2015.08.009) 证明了将正方形分成 5 个全等凸多边形时也只能得到矩形, 2022 年 [Maldonado 与 Roldán-Pensado](https://doi.org/10.1016/j.disc.2022.112800) 将这一结论推进到 7 份与 9 份. 对 *n* = 3 或 *n* ≥ 5 的正 *n* 边形, [Basit 与 Lángi](https://arxiv.org/abs/2109.14264) 在 2024 年发表的论文中证明, 将其分成 3 个同胚于闭圆盘的全等部分仅当 *n* 是 3 的倍数时才可能, 且三份必由绕中心旋转 120° 彼此得到. 放宽连通性限制后, 问题呈现出丰富得多的现象, 同时在三等分等情形下依然保留着非平凡的障碍.

关于允许不连通的一般等分问题, 已有公开进展主要集中在正三角形和正六边形上. 2016 年, Mikhail Patrakeev 在 [*Kvantik*](https://kvantik.com/issue/pdf/2016-05.pdf#page=9) 上给出了正三角形的全等五等分, 并于 2017 年在 [*The American Mathematical Monthly*](https://doi.org/10.4169/amer.math.monthly.124.6.547) 正式发表, 同时提出能否将 5 推广到任意正整数以及能否改用连通开集实现. 随后 [Andrey Garkavy](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) 将其中每份一分为二得到十等分, [Pavel Guzenko](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) 找到了十五等分的构造并由此得到三十等分. 对于正六边形, [Fedor Kuyanov](https://kvantik.com/issue/pdf/2025-05.pdf#page=10) 除了分成 3 的倍数份的常规构造外, 给出了任意偶数份的不连通构造, 并在 2024 年利用 [SAT 求解器](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing)找到了五等分与七等分的构造.

附带的 Lean 代码证明了:

1. [正 *n* 边形能被三等分当且仅当 *n* = 4 或 *n* 是 3 的倍数](RegularPolygon/Three.lean).
2. [任意正多边形都能四等分](RegularPolygon/Four.lean) (非构造性证明).

本仓库还提供了如下精确构造:

1. [正五边形](pentagon.zh-CN.svg), [正七边形](heptagon/heptagon.zh-CN.svg), [正九边形](nonagon/nonagon.zh-CN.svg)的四等分.
2. [正十二边形的九等分](dodecagon/README.zh-CN.md).
3. [正八边形的六等分](octagon/README.zh-CN.md).
