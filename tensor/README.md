# GN55 · 三层列联表的实张量秩

[L-goldbach-gn55-latent-classes-commutator](https://www.goldbach.tech/api/task?lemma=L-goldbach-gn55-latent-classes-commutator) · [复现步骤](../README.md#replay)

**原命题未解决。** 这组文件给出两种互补的证书。第一种可以检验在一组偶数上共用一个整数矩阵是否有望成功。第二种允许在单个张量中把一行的部分数据留空。

## 目标与分块矩阵

令 $n\ge65536$ 为偶数。对每个 $3\le p<n$ 且 $p,n-p$ 均为奇素数的标签，用 $\lfloor p/2\rfloor$ 的最低两位 $d$ 进制数分别定位列和行，再把商模 4 的结果作为层号。只保留第 0、1、2 层 $X,Y,Z$。这里 $d$ 等于不超过 $n$ 的二进制位数的最大二幂的一半。目标是任意实三因子分解的项数 $r$ 都满足 $2r\ge 3d$。

[Round5.lean](Round5.lean) 汇总了前五轮结果，`GN55.frozen` 保留目标。令

$$
M=\begin{pmatrix}0&Z&-Y\\-Z&0&X\\Y&-X&0\end{pmatrix}.
$$

每个分解项对应一个秩至多为 2 的贡献。`block_rank` 给出 $\operatorname{rank}(M)\le 2r$。因 $d$ 为偶数，`enough` 只需 $\operatorname{rank}(M)\ge3d-1$，无需假设任何切片可逆。`modular_minor` 可用模某个整数非零的子式给出证书。某个模数下的降秩不能推出实张量存在更短分解。

## 一组偶数能否共用一个投影

对同一维度的非空偶数集 $S$，写 $M_n$ 为对应分块矩阵。令

$$
A=\sum_{n\in S}M_n,\quad B=\sum_{n\in S}M_n M_n^\top,\quad
F(V)=\sum_{n\in S}\operatorname{tr}(VM_n),\quad
G(V)=\sum_{n\in S}\lVert VM_n\rVert_F^2 .
$$

`batch_some` 的充分条件是存在整数矩阵 $V$ 使 $F(V)^2>K G(V)$，其中 $K=|S|(3d-2)$。它只保证组内**至少一张**表满足秩下界。

[Optimal.lean](Optimal.lean) 的 `batch_exact` 给出可检验的充要判据。给定整数矩阵 $T$ 和正整数 $a$，若 $TB=aA^\top$，则对于任意非负整数 $K$，

$$
(\exists V\ \text{整数矩阵},\ F(V)^2>K G(V))\quad\Longleftrightarrow\quad F(T)>Ka.
$$

因此找到上述方程的一组解后，便能一次判定所有整数投影。这个判定只针对该矩不等式。

**外部精确计算。** 在 524288 到 524346 的 30 个偶数上，$d=8$，阈值为 22。下表展示 $F(T)/(a|S|)$，小数仅用于阅读，程序比较整数。

| 分组 | 组数 | 得分 | 越过阈值 |
|---|---:|---:|---:|
| 首个偶数单独作对照 | 1 | 24 | 1 |
| 整段 | 1 | 约 3.4152 | 0 |
| 按模 3 分组 | 3 | 约 5.12 至 5.73 | 0 |
| 按模 15 分组 | 15 | 最高约 14.16 | 0 |
| 前两个偶数及首个与相距 6 的偶数组成的两对 | 2 | 各自低于 22 | 0 |

[验算器](verify_batch6.py) 通过试除重建三层，核对 [22 份数据](exact_batch6.json) 的法方程、得分和方差。这 21 个多表组都无法通过上述测试。结果没有覆盖其他分组、其他窗口或其他秩证书。

## 一个可以忽略部分记录的单表证书

[ForcedPair.lean](ForcedPair.lean) 和 [Stripe.lean](Stripe.lean) 处理第 0 层同一行的若干格子。先把第 $r$ 行中列号属于 $J$ 的格子清零，所得分块矩阵记为 $M_0$。`robust6` 要求存在 $UM_0=aI$、$a>0$ 和 $b+f>0$ 的权重（源码四元组为 $b,c,e,f$）。对每个 $j\in J$ 验证

$$
bU_{(2,j),(1,r)}-cU_{(1,j),(1,r)}+eU_{(2,j),(2,r)}-fU_{(1,j),(2,r)}\ge0 .
$$

满足这些条件时，无论将这些位置回填为何种非负实数，张量仍满足要求的秩下界。其余位置保持不变。这个判据无需验证每一种回填。

[独立验算器](verify_row6.py) 检查 [五份整数证书](row6.json)。下标从零起，JSON 中 `keep` 表示清零后允许回填的列。

| n | 行 | 可回填格数 | 原有记录数 |
|---:|---:|---:|---:|
| 524288 | 1 | 6 | 106 |
| 524290 | 4 | 6 | 176 |
| 524294 | 1 | 6 | 109 |
| 524312 | 3 | 6 | 102 |
| 524346 | 3 | 7 | 262 |

这两组数值结果由 Python 逐项复算。Lean 证明的是一般性判据。尚不清楚哪些算术条件能保证每个偶数都存在足够强的单表证书。

## 其他入口

- `spreading_numeric` 和 `no_blank_run` 约束区间内的非空表和占用格数。占用多个格子不足以推出高秩。
- `moment_one` 和 `moment_two` 把矩展开为素数计数。[Wheel.lean](Wheel.lean) 和 [Sift.lean](Sift.lean) 给出联合余类筛上界，保留补数等于筛素数的例外。
