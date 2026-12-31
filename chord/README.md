# GN54 · 删除标签后的圆周弦长刚性

[L-goldbach-gn54-circle-chord-erasure-rigidity](https://www.goldbach.tech/api/task?lemma=L-goldbach-gn54-circle-chord-erasure-rigidity) · [复现步骤](../README.md#replay)

**原命题未解决。** 几何部分可以完全替换为带权割条件。我们还给出失败时必须出现的局部异常，以及两种保留了算术前提的筛法归约。

## 1. 只用整数和有限图表述原问题

固定偶数 $n\ge65536$。让 $d$ 为不超过其二进制位数的最大二幂，$b=d/2$。标签集 $C$ 由满足 $p,n-p$ 均为奇素数的 $p$ 组成。参考点 $i$ 的辐角为 $4^i$ 弧度，编号从 0 到 $2d-1$。写 $h=\lfloor p/2\rfloor$，把每个标签放在二部图的边

$$
(h\bmod d,\quad d+(\lfloor h/d\rfloor\bmod d))
$$

上。边权为标签数。删除一条权重为 3 的边需要删除 3 个标签。

[Chord.lean](Chord.lean) 的 `rigid_iff_cuts` 和 `original_iff_arithmetic` 给出双向归约。

> 允许任删至多 $b$ 个标签而仍保留全部点对弦长，等价于对每个顶点 $v$，移去 $v$ 及其关联边后，剩下的每个非平凡割的总权重都严格大于 $b$。

这里移去顶点是检验刚性的手段，题面允许删除的对象仍是标签。

**为什么是严格大于？** 若有割重恰好等于预算，删去全部跨割标签，将割的一侧绕经过圆心与 $v$ 的直线反射。剩余约束仍成立，但另一侧与被反射点之间有弦长改变。反向上，割条件让任意合法删除后的图在移去任意一个顶点后仍连通。每条保长弦对应两种角差符号，四进制幂的分离性及 $\pi$ 的无理性排除了相互矛盾的局部方向。

`row_residue` 给出一个必要条件。若原命题成立，则每个奇余类 $2a+1\bmod 2d$ 至少有 $b+2$ 个标签。因此 `original_mass` 要求 $|C|\ge d(b+2)$，`large_goldbach` 推出相应范围的两素数表示。这里没有反向使用哥德巴赫猜想。

## 2. 定位异常

[Concentration](Concentration.lean)、[Mirror](Mirror.lean)、[Collision](Collision.lean) 与 [Residue3](Residue3.lean) 整理格子权重、补数变换与碰撞项。[Signed.lean](Signed.lean) 的 `original_iff_one_signed` 把全称割检验换为每个偶数上一个最弱割的检验。

令 $U$ 为跨割格子集，$s=|U|$，$T=|C|$，$m=d^2$，$H$ 为这些格子的标签总数。`mask_square` 将 $4(sT-mH)^2$ 展开为对角平方和及两倍带符号相关项 `maskContrast`。若 $T\ge2d^2$ 而 $H\le b$，则 `bad_cut_large` 强迫该相关项严格大于 $(sT)^2$。总标签数不足时仍须使用完整的 `CriticalTest`。

[Star.lean](Star.lean) 的 `Admissible.star` 表明任何合法割都含有同一行或同一列的 $b$ 个格子。因此失败时，这 $b$ 个格子的标签总数至多为 $b$。设 $f(z)\le Lw(z)$，其中 $w$ 是格子标签数且 $0\le L\le\mu$。`star_deficit` 进一步强迫某个顶点 $t$ 满足

$$
\sum_{z\text{ 与 }t\text{ 关联}}\max(0,\mu-f(z))^2\ge b(\mu-L)^2 .
$$

[Jump](Jump.lean) 和 [Isolation](Isolation.lean) 可用于研究异常在邻域中的变化。平均损失很小依然可能漏掉一个指定的偶数。

## 3. 第七轮保留的两个条件

| 模块 | 可复用的结论 | 仍需证明 |
|---|---|---|
| [Rough.lean](Rough.lean) | `pool_floor` 在陈筛主项及误差条件下给出候选池下界。`prime_from_pool` 用奇偶和把候选池连接到真实格子权重 | 排除候选补数几乎全是两个素数的乘积 |
| [Anchor.lean](Anchor.lean) | `prime_second_zero` 证明 Vaughan 分解的第二项在素数上消失。`bad_star` 把坏割变成固定偶数上的负偏差 | 为每个充分大的偶数同时控制主项和各顶点的负部，并处理全部初始范围 |

具体地，只取 $n/3\le p\le 2n/3$ 的素数作为首项。若每格的第一项至少为 $K$，`original_of_balance` 要求每个顶点处第二项的负部总和严格小于

$$
bK-b\log n-\operatorname{powerLoss}(n).
$$

还须取 $1\le U$、$3U<n$，并验证截止点前的所有偶数。这里只给出条件推论，没有获得所需的逐点上界。研究中引用的两个社区模块、版本和用法见[来源说明](../README.md#sources)。
