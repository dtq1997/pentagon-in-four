<div align="center">

# 多边形的等分问题

[English](README.md)

<p>
  <a href="pentagon.zh-CN.svg"><img src="pentagon.webp" width="640" alt="正五边形分成四份全等的图形, 同色小块整体经旋转和翻面与其余三色逐一重合, 点击查看四角对称与旋转关系图."></a>
  <br>
  <sub>正五边形的四等分</sub>
</p>

</div>

本仓库搜集整理与多边形等分问题相关的结果. 这里的等分指将多边形划分为若干份, 各份由有限个多边形组成且内部两两不交, 它们作为平面点集在等距变换下各自全等, 其中允许反射. 我们还允许每个等分块不连通.

正多边形首先有如下几类常规构造. 对正 $n$ 边形, 连接中心与各顶点及边中点可将其分为 $2n$ 个全等直角三角形, 对任意 $k \mid 2n$, 每相邻 $2n/k$ 块合并一份即可得 $k$ 等分. 对正 $2m$ 边形, 借助菱形剖分也能得到任意 $km$ 等分. 对正三角形, 容易得到其 $kt^2$ 等分, 其中 $k \in \{1, 2, 3, 6\}$. 对正方形, 显然能得到其任意 $k$ 等分.

若要求每份连通甚至限定形状, 正多边形的全等分割会受到很强的几何限制. 对正三角形, 若要求分成全等三角形, 2018 年 [Beeson](https://arxiv.org/abs/1812.07014) 证明了份数不能是大于 $3$ 的素数. 对无平方因子正整数 $k \gt 3$, 2020 年 [Laczkovich](https://doi.org/10.1007/s00454-019-00143-5) 证明了存在正整数 $t$ 使得正三角形能分成 $kt^2$ 个全等三角形当且仅当椭圆曲线 $y^2 = x(x - k)(x + 3k)$ 或 $y^2 = x(x + k)(x - 3k)$ 中至少一条有正秩, 由此排除了所有模 $24$ 余 $7$ 的素数. 结合弱 BSD 猜想, 除去模 $24$ 余 $1, 2, 3, 7, 14$ 这五类之外的无平方因子数都满足条件, 这五类情形下的讨论则参见 2001 年 [Yoshida](https://doi.org/10.2206/kyushujm.55.387) 的工作. 对正方形, 1994 年 [Maltby](https://doi.org/10.1016/0097-3165%2894%2990049-3) 证明了将其分成 $3$ 个同胚于闭圆盘的全等部分时每块必为矩形. 2016 年 [Yuan, C. T. Zamfirescu 与 T. I. Zamfirescu](https://doi.org/10.1016/j.disc.2015.08.009) 证明了将正方形分成 $5$ 个全等凸多边形时也只能得到矩形, 2022 年 [Maldonado 与 Roldán-Pensado](https://doi.org/10.1016/j.disc.2022.112800) 将这一结论推进到 $7$ 份与 $9$ 份. 对一般的正 $n$ 边形, 当 $n = 3$ 或 $n \geqslant 5$ 时, 2024 年 [Basit 与 Lángi](https://arxiv.org/abs/2109.14264) 证明了将其分成 $3$ 个同胚于闭圆盘的全等部分仅当 $n$ 是 $3$ 的倍数时才可能, 且三份必由绕中心旋转 $120^\circ$ 彼此得到. 放宽连通性限制后, 问题呈现出丰富得多的现象, 尽管在本仓库所关心的三等分意义下依旧只有平凡结果.

关于允许不连通的一般等分问题, 2026 年 12 月以前已有公开进展主要集中在正三角形和正六边形上. 2016 年, Mikhail Patrakeev 在 [*Kvantik*](https://kvantik.com/issue/pdf/2016-05.pdf#page=9) 上给出了正三角形的全等 $5$ 等分, 并于 2017 年在 [*The American Mathematical Monthly*](https://doi.org/10.4169/amer.math.monthly.124.6.547) 正式发表, 同时提出能否将 $5$ 推广到任意正整数以及能否改用连通开集实现. 2020 年, [*Kvantik*](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) 刊出了 Andrey Garkavy 将每份一分为二得到的 $10$ 等分, 以及 Pavel Guzenko 给出的 $15$ 等分与 $30$ 等分构造. 从而对任意 $k \in \{1, 2, 3, 5, 6, 10, 15, 30\}$, 正三角形都能 $kt^2$ 等分. 对于正六边形, 2024 年 Fedor Kuyanov 利用 [SAT 求解器](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing)找到了 $5$ 等分与 $7$ 等分的构造, 并于 2025 年在 [*Kvantik*](https://kvantik.com/issue/pdf/2025-05.pdf#page=10) 上发表, 同时给出了任意 $2k$ 等分的不连通构造. 从而对 $k = 1, 5, 7$ 以及所有 $2$ 或 $3$ 的倍数, 正六边形都能 $k$ 等分. 2026 年 12 月, Fedor Kuyanov 又在 [Facebook](https://www.facebook.com/share/p/14yryF6RaSr/) 上分享了关于一般正多边形等分的新进展与构造.

## Lean 形式化结果

本仓库附带的 Lean 代码证明了如下结果:

**[命题 1](RegularPolygon/Three.lean).** 正 $n$ 边形能被三等分当且仅当 $n = 4$ 或 $n$ 是 $3$ 的倍数.

**[命题 2](RegularPolygon/Four.lean).** 任意正多边形都能四等分.

*说明.* 命题 2 的证明是非构造性的, 主要技术源自 1990 年 [Laczkovich](https://doi.org/10.1515/crll.1990.404.77) 等人关于化圆为方的工作. 待定好四等分块之间的等距变换后, 可以把问题转化为在某个无穷图中取出顶点度均为 $1$ 的生成子图, 每一种取法都对应于一种分割方式.

## 精确构造

本仓库还提供了如下精确构造:

1. [正五边形](pentagon.zh-CN.svg), [正七边形](heptagon/heptagon.zh-CN.svg), [正九边形](nonagon/nonagon.zh-CN.svg)的四等分.
2. [正十二边形的九等分](dodecagon/README.zh-CN.md).
3. [正八边形的六等分](octagon/README.zh-CN.md).

## 参考文献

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
