# GN54 约瑟夫最后两席 · 用核空间里的交叉奇偶给出下界

[原题与旧版正向工作](../../josephus/README.md) · [已经公开的反向样本和独立重放](../../2027-01-01/josephus-refute/README.md) · [本次合并源码](MatrixPartial.lean) · [复编说明和归属](../README.md)

本次新增的是**对任意给定的测试列都有效的下界证明**。旧样本只用来解释何时值得增加测试。没有新一轮反例搜索。

给定偶数 n≥2^18，k=⌊log₂n⌋。原题按步长计数，两端素数标签的补数均为素数时该步长成功。不同步长即使产生同一对席位也分别计数。记 W 为成功步长集。

## 由边界读出奇偶

令 z=2^⌈2(k+1)/5⌉，y=⌊√n⌋，M 为 z<p≤y 的素数之积。顶点 v 的补数记作 bᵥ。先去掉任一端补数有不大于 z 的素因子的步长，再要求 gcd(M²,bᵤbᵥ)≤y，得到余图 R。[source_data](MatrixPartial.lean) 等引理保证成功步长仍在其中，失败边恰有一个坏端，中段命中按重数至多一次。

取 T⊆R。把每条失败边定向到坏端。偶度顶点的贡献在模二下抵消，故只要知道 T 的奇度顶点集合 ∂T 中坏点数的奇偶，就能配合 |T| 的奇偶读出 |T∩W| 的奇偶。源码用同一个雅可比符号掩码实现这个读出，见 [thin_eq 附近](MatrixPartial.lean#L7128)。不需要把各边视为独立随机变量。

## 增加一次交叉检验

取 E⊆R。每个步长 c 配两列 x_c、y_c，矩阵在二元域上计算。只保留 E 内成功列所得矩阵记作 X、Y。由上述奇偶读出各条目的值，获得

    K = X Xᵀ，  U K = 0，  J = (U X) Yᵀ。

因为 im K ⊆ im X ∩ ker U，有 rank K + rank(UX) ≤ rank X。再由秩不等式 2 rank X ≤ rank K + |E∩W| 和 rank J ≤ rank(UX)，得到

    |E∩W| ≥ rank K + 2 rank J。

见 [defect](MatrixPartial.lean#L7218)、[radical_bound](MatrixPartial.lean#L7242) 和 [split_radical](MatrixPartial.lean#L7285)。最后一条把两个不交步长集的下界与实际奇偶读出连接起来。非零核向量不保证交叉秩为正。

**未解决的量词。** 仍需保证每个合规 n 都有足够强的测试，或另证 W 的大小至少为 ⌊k/3⌋。先前有限样本的改进不承担这一证明。合并文件只导入 Mathlib，与旧版文件有重复声明，应独立编译。Kevinsonal-1 使用 OpenAI Codex 辅助研究及复核。
