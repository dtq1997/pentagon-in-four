<div align="center">

# 正 $n$ 边形的 $3n$ 等分

[English](README.md) · [单份示意图](../pentagon-15/pentagon-15-focus.svg) · [符号核验脚本](verify.py)

<p>
  <a href="../pentagon-15/pentagon-15.svg"><img src="../pentagon-15/pentagon-15.svg" width="520" alt="正五边形的十五等分示意图, 每份由四个两两不交的简单闭多边形组成."></a>
  <br>
  <sub>正五边形的十五等分</sub>
</p>

</div>

**命题.** 对任意整数 $n \geqslant 3$, 正 $n$ 边形都可以划分为 $3n$ 个全等的部分. 每份由有限个闭多边形组成且各份内部两两不交, 彼此在允许反射的平面等距变换下相互重合. 当 $n \geqslant 5$ 为奇数时, 每份可以取为四个两两不交的简单闭多边形的并, 其顶点数依次为 $6, 4, 5, 6$, 总计 $21$ 个顶点, 与 $n$ 无关.

## 奇数 $n \geqslant 5$ 的显式构造

将平面等同于 $\mathbb{C}$, 并取

$$
\theta := \frac{\pi}{n}, \qquad r := \mathrm{e}^{\mathrm{i}\theta}, \qquad \rho := r^2, \qquad L := \frac{3}{1 + 2\cos\theta}.
$$

考虑顶点为 $3(1 + r^{-1})\rho^j$ 的正 $n$ 边形 $P_n$, 其中 $0 \leqslant j < n$. 下文构造紧集 $X \subset \mathbb{C}$, 使其经如下 $3n$ 个平面等距变换得到的像铺满 $P_n$:

$$
\rho^j X, \qquad \rho^j(X + 1), \qquad -\rho^j(\bar X + 1), \qquad 0 \leqslant j < n.
$$

记 $A := (s + 1)/2$ 与 $B := (s - 1)/2$. 对复表达式 $F(s, u)$ 与上界函数 $a(s)$, 以 $[F(s, u)]_{a(s)}$ 表示由参数范围 $1 \leqslant s \leqslant 2$ 与 $0 \leqslant u \leqslant a(s)$ 扫出的闭凸多边形. 令 $X := X_1 \cup X_2 \cup X_3 \cup X_4$, 其中每个 $X_i$ 为下表第 $i$ 行两块凸多边形之并:

| 分块 | 第一小块 | 第二小块 |
|---|---|---|
| $X_1$ | $[s + (r - 1)u]_A$ | $[s + (\bar r - 1)u]_A$ |
| $X_2$ | $[-s + (1 - r)u]_B$ | $[-s + (1 - \bar r)u]_B$ |
| $X_3$ | $[3\bar r + s + (\bar r^3 - 1)u]_{A + L/2}$ | $[3\bar r + 3 - s + (1 - \bar r)u]_B$ |
| $X_4$ | $[-3r - s + (1 - r^3)u]_{B + L/2}$ | $[-3r - 3 + s + (r - 1)u]_A$ |

## 连通分支与顶点数

当 $n \geqslant 5$ 为奇数时, 有 $0 < \theta \leqslant \pi / 5$. 记 $c := \cos\theta$ 与 $d := \sin\theta$, 则 $c \geqslant \cos(\pi/5) > 3/4$ 且 $d > 0$, 从而 $L = 3 / (1 + 2c) < 6/5$. 同时有 $\cos 3\theta \geqslant \cos(3\pi/5) > -1/2$ 与 $\sin 3\theta > 0$.

首先验证四个分块连同闭包两两不交. 当 $1 \leqslant s \leqslant 2$ 时, 有 $1 \leqslant A \leqslant 3/2$ 与 $0 \leqslant B \leqslant 1/2$. 比较实部可得, 在 $X_1$ 上有 $\operatorname{Re} \geqslant s - (1 - c)A > 0$, 而在 $X_2$ 上有 $\operatorname{Re} \leqslant -s + (1 - c)B < 0$. 在 $X_3$ 的第一小块上有

$$
\operatorname{Re} \geqslant 3c + s - (1 - \cos 3\theta)(A + L/2) > \frac{9}{4} + s - \frac{3}{2}\left(\frac{s + 1}{2} + \frac{3}{5}\right) = \frac{s}{4} + \frac{3}{5} > 0,
$$

第二小块的实部为 $3c + (3 - s) + (1 - c)u > 0$. 类似地, 在 $X_4$ 的第一小块上有

$$
\operatorname{Re} \leqslant -3c - s + (1 - \cos 3\theta)(B + L/2) < -\frac{9}{4} - s + \frac{3}{2}\left(\frac{s - 1}{2} + \frac{3}{5}\right) = -\frac{s}{4} - \frac{21}{10} < 0,
$$

第二小块的实部为 $-3c - (3 - s) - (1 - c)u < 0$. 于是 $X_1 \cup X_3$ 位于开右半平面, 而 $X_2 \cup X_4$ 位于开左半平面. 再比较虚部. 在 $X_1$ 上有 $\operatorname{Im} \geqslant -3d/2$, 而在 $X_3$ 的两小块上分别有 $\operatorname{Im} \leqslant -3d$ 与 $\operatorname{Im} \leqslant -3d + dB \leqslant -5d/2$. 在 $X_2$ 上有 $\operatorname{Im} \geqslant -d/2$, 而在 $X_4$ 的两小块上分别有 $\operatorname{Im} \leqslant -3d$ 与 $\operatorname{Im} \leqslant -3d + dA \leqslant -3d/2$. 因此 $X_1, X_2, X_3, X_4$ 的闭包两两不交.

在每个 $X_i$ 中, 两块凸多边形恰在 $u = 0$ 对应的长度为 $1$ 的水平线段处相接, 且分别位于该线段所在直线的两侧, 因而其并构成一个简单闭多边形. 根据 $s = 1$ 与 $s = 2$ 处 $u$ 的上界是否为零, 四行两小块的形状依次为两个四边形, 两个三角形, 一个四边形与一个三角形, 两个四边形. 核对每个共享端点处两邻边的方向比可知均不共线:
- 在 $X_1$ 的两个共享端点处, 邻边方向分别为 $r - 1$ 与 $\bar r - 1$, 其商 $-r$ 非实.
- 在 $X_2$ 中, 端点 $-2$ 处邻边方向为 $1 - r$ 与 $1 - \bar r$, 商为 $-r$. 端点 $-1$ 处两条斜边方向为 $-(1 + r)$ 与 $-(1 + \bar r)$, 商为 $r$, 均非实.
- 在 $X_3$ 中, 端点 $3\bar r + 1$ 处邻边方向为 $\bar r^3 - 1$ 与 $1 - \bar r$, 其商 $-(1 + \bar r + \bar r^2)$ 非实. 端点 $3\bar r + 2$ 处邻边方向为 $\bar r^3 - 1$ 与 $-(1 + \bar r)$, 其商的虚部为 $\sin(3\theta/2)\cos\theta / \cos(\theta/2) > 0$.
- 在 $X_4$ 的两个共享端点处, 邻边方向均为 $1 - r^3$ 与 $r - 1$, 其商 $-(1 + r + r^2)$ 非实.

于是两块沿公共边拼接后不产生平角, 顶点数为两块顶点数之和减 $2$. 四个分块的顶点数依次为 $6, 4, 5, 6$, 合计 $21$ 个顶点.

## 有向边界相消与单重覆盖

记 $w := -r$. 因为 $n \geqslant 5$ 为奇数, 所以 $w^n = (-1)^n \mathrm{e}^{\mathrm{i}\pi} = 1$, 且 $w$ 与 $\rho = r^2$ 生成同一个 $n$ 阶循环群 $\langle w \rangle = \langle \rho \rangle$. 由 $-1 = w^{-1} r$ 可知, 第三族像 $\{-\rho^j(\bar X + 1) : 0 \leqslant j < n\}$ 与 $\{\rho^j r(\bar X + 1) : 0 \leqslant j < n\}$ 完全一致. 同时外框 $P_n$ 的逆时针边界恰为从 $3r(1 + r)$ 指向 $3r^3(1 + r)$ 的单条有向边在 $\langle w \rangle$ 下的轨道.

将全部坐标放大 $2$ 倍, 并利用恒等式

$$
L(r^{\pm 3} - 1) = \frac{3(r^{\pm 3} - 1)}{1 + r + r^{-1}} = 3r^{\pm 1}(r^{\pm 1} - 1)
$$

消去 $L$, 则八块凸多边形, 它们的平移像与反射像以及外框边的全部顶点都化为整数 Laurent 多项式环 $\mathbb{Z}[w, w^{-1}]$ 中的元素. 为每块凸多边形赋予逆时针定向, 反射 $z \mapsto r\bar z$ 下反转定向, 外框 $P_n$ 赋予权 $-1$.

所得全部有向边 $p \to q$ 的边向量 $d(w) := q(w) - p(w)$ 在 $\mathbb{Z}[w, w^{-1}]$ 中均满足 $d(w) = \sigma w^k d(w^{-1})$, 其中 $\sigma \in \{1, -1\}$ 且 $k \in \mathbb{Z}$. 代入 $w = -r$ 后有 $d / \bar d = \sigma w^k$, 它唯一决定该边所在无向直线的方向. 将同一直线上的有向线段视为 $1$-链, 无论如何选定该直线的正向, 有向线段 $p \to q$ 在起点 $p$ 处的重数跳跃均为 $+1$, 在终点 $q$ 处均为 $-1$. 在循环群 $\langle w \rangle$ 的旋转作用下, 三元组 $(p, \sigma, k)$ 变为 $(w^j p, \sigma, k + 2j)$:
- 若 $p \neq 0$ 且最低次幂为 $a$, 将整条轨道平移至代表元 $(w^{-a} p, \sigma, k - 2a)$ 不改变该轨道在各点各方向上的总跳跃.
- 若 $p = 0$, 因为 $n$ 为奇数, 整数 $2$ 模 $n$ 可逆, 故 $k + 2j$ 遍历模 $n$ 的全部剩余类, 轨道仅由 $\sigma$ 决定.

脚本 [verify.py](verify.py) 在 $\mathbb{Z}[w, w^{-1}]$ 中精确计算上述全部形式轨道的跳跃系数, 核验每个轨道的总系数恒为零, 且该代数恒等式不依赖具体的 $n$. 即使不同形式多项式在某个 $n$ 下取到相同复数点, 各自为零的贡献相加仍为零. 由此在每条支撑直线上从无穷远处沿直线累加跳跃, 有向边逐段完全抵消, 即 $3n$ 份像的逆时针边界之和等于 $P_n$ 的逆时针边界. 取绕数可知, 避开有限条边界线段后, 位于 $P_n$ 内的每一点恰落在一份的内部, 位于 $P_n$ 外的每一点落在零份的内部. 由于每份及 $P_n$ 均为自身内部的闭包, 这 $3n$ 份内部两两不交且并集恰为 $P_n$.

## 正三角形与偶数边形

当 $n = 3$ 时, 沿平行于三边的直线将正三角形均分为 $9$ 个全等小正三角形即可.

当 $n = 2a$ 为偶数且 $a \geqslant 2$ 时, 取 $\theta := \pi / (2a)$, 记 $c := \cos\theta$ 与 $s := \sin\theta$. 适当旋转缩放 $P_{2a}$, 使其中心在原点 $O = (0, 0)$, 一个顶点为 $(c, s)$, 相邻边中点为 $(c, 0)$, 记这三个点构成的直角三角形为基本区域 $D$. 沿 $O$ 出发的两条对称射线交替取点

$$
P_j := \cos(j\theta)\begin{cases}
(c, s), & j \text{ 为偶数},\\
(1, 0), & j \text{ 为奇数},
\end{cases}
\qquad 0 \leqslant j \leqslant a.
$$

于是 $P_0 = (c, s)$ 为顶点, $P_1 = (c, 0)$ 为边中点, 而 $P_a = O$ 为中心. 当 $0 \leqslant j \leqslant a - 2$ 时, 沿线段 $P_{j+1} P_{j+2}$ 从 $\triangle O P_j P_{j+1}$ 切下三角形 $T_j := \triangle P_j P_{j+1} P_{j+2}$, 剩余部分恰为 $\triangle O P_{j+1} P_{j+2}$, 由此将 $D$ 划分为 $a - 1$ 个三角形 $T_0, \dots, T_{a-2}$.

将 $T_j$ 沿射线 $O P_j$ 反射. 因为两条射线夹角为 $\theta$, 结合恒等式 $\cos(j\theta) + \cos((j + 2)\theta) = 2c\cos((j + 1)\theta)$ 可知, 该反射将 $P_{j+1}$ 映至 $P_j + P_{j+2} - P_{j+1}$, 从而 $T_j$ 与其镜像拼成一个以 $P_j P_{j+2}$ 为对角线的菱形 $Q_j$. 因为每条射线 $O P_j$ 都是 $P_{2a}$ 的对称轴, 记 $R$ 为绕原点逆时针旋转 $2\theta$, 则对每个 $j$, 族 $\{R^m Q_j : 0 \leqslant m < 2a\}$ 恰好无重叠地覆盖 $T_j$ 在 $P_{2a}$ 对称群下的全部 $2a$ 个保向像与 $2a$ 个反向像.

记向量 $U := (0, s)$, 则对每个 $0 \leqslant j \leqslant a - 2$ 有

$$
P_{j+1} - P_j = \begin{cases}
-R^{-j/2} U, & j \text{ 为偶数},\\
R^{(j+1)/2} U, & j \text{ 为奇数}.
\end{cases}
$$

由于 $R^a = -I$, 对每个 $j$ 存在整数 $k_j$ 使旋转像 $R^{k_j} Q_j$ 恰有一组边向量等于 $U$. 因为不同的 $T_j$ 在基本区域 $D$ 中内部两两不交, 令 $Y := \bigcup_{j=0}^{a-2} R^{k_j} Q_j$, 则 $Y$ 是 $a - 1$ 个共边向量 $U$ 的菱形之并, 且 $\{R^m Y : 0 \leqslant m < 2a\}$ 铺满 $P_{2a}$. 最后将 $Y$ 中的每个菱形沿向量 $U$ 三等分, 取各菱形的第一条并成原型 $Y_0$, 则 $Y$ 分解为 $Y_0$ 以及平移像 $Y_0 + U/3$ 与 $Y_0 + 2U/3$, 再施以全部 $2a$ 个旋转 $R^m$ 即得 $P_{2a}$ 的 $3n$ 等分.

偶数边形的另一种构造可参见 [4454aa 的三格拼法](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md).
