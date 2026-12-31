# GN54 素数曲率链 · 局部可容许性和最长链的支持集

`L-goldbach-gn54-prime-curvature-chain`。[原题、上批判据与两个实例](../../curvature/README.md)。此次合并正向接续和反向删点研究。下面区分一般命题、具体整数上的计算和未完成的解析路线。

## 正向 · 曲率根恒为 5 的局部模型

取 Fᵢ=x+iv+15i(i−1)，二阶差为 30。对每个素数 p≥7 及任意给定 n 模 p，[Five.lean](Five.lean) 的 `difference` 证明可以取非平方元 s,t，使 t−s=n/15。令 x=−15s，v=15，则在模 p 下

    Fᵢ = 15(i²−s)，    n−Fᵢ = 15(t−i²)。

两者对所有 i 同时非零，见 `admissible`。对于 p=2,3,5，取 v=0 并让 x 避开 0 和 n 即可，p=2 时使用 n 为偶数。这后三个模数在此给出直接论证。x,v 可随 p 变动。局部避零不能保证在给定整数区间中同时取到真素数。

[ExactSupport](ExactSupport.lean)、[Survival](Survival.lean)、[KernelCount](KernelCount.lean) 记录有限计数、损失及带假设的递推估计。[MovingEnds](MovingEnds.lean)、[Mixed](Mixed.lean)、[Switchable](Switchable.lean)、[OnePoint](OnePoint.lean)、[TwoPoint](TwoPoint.lean) 分别处理端点变化、多条件选择、质量损失与局部连接。具体适用前提见每个定理。

**待核验的方向**　能否用一维素数表和固定阶 Gowers 范数控制真双素前缀的长度？相关文献包括 [Teräväinen 的预印本，定理 1.1](https://arxiv.org/abs/2610.03707) 及[上一批文献](../../SOURCES.md)。内部纸面分析讨论的是典型目标上的增长段长，尚未独立核验其解析推导，未给出具体增长率或逐 n 的全长结论。此处只收录已核验的局部结论和有限检验。

## 反向 · 何时能从两侧深度判断接续

[PeelCore.lean](../curvature-refute/PeelCore.lean) 的 `exact_core` 证明，在所给关系和状态集合上存在长 t+2h 步的路，等价于从两侧各剥离 h 层后的集合里存在长 t 步的路。[PeelCharge](../curvature-refute/PeelCharge.lean) 对边 u→v 使用编号 min(2L(u),2R(v)+1)，研究不同深度的编号和归属。[PruneLane](../curvature-refute/PruneLane.lean)、[TripleLoss](../curvature-refute/TripleLoss.lean)、[IsolatedCore](../curvature-refute/IsolatedCore.lean) 分别涉及几何上界证书、损失计数和孤立区域的条件判据。没有构造出原题反例。

## 正反向交叉核对 · k=25，n=60119912

顶点是递增的连续两项 (x,y)，每项及其补数必须为素数。转到 (y,z) 要求 x+z−2y=6r，r 为不超过 625 的素数。n≡2 (mod 6) 且所有坐标和补数都大于 3，故每项只能为 1 (mod 6)。相邻步差严格增加，每次最多增加 6×619。枚举时只保留步差不大于 1342176 的顶点。若一条至少 14 项的链末步差大于该值，末 13 个步差之和至少为 13×1342177−78×6×619，已经超过坐标区间长度 2²⁴。因此这个剪枝保留了所有长度至少 14 的链。

用 L、R 表示从左到达、向右可延伸的最大转移步数。一次转移增加一项，故最长链的项数为 max(L+R)+2。发布重放用两个独立的 16 位数组保存未截断深度，计算完才将统计表下标截到 177 以与原始表逐格比较。

| 量 | 原图 | 删去原图全部最长链所用坐标后 |
|---|---:|---:|
| 合法坐标 | 82,667 | 81,496 |
| 满足步差限制的点对 | 522,735,108 | 509,069,442 |
| 转移边 | 1,720,309,052 | 1,654,939,634 |
| 最长链项数 | 354 | 339 |
| 最长链使用的不同坐标数 | 1,171 | 6,188 |
| 在最长链上的状态数 | 1,519 | 32,553 |
| 在最长链上的边数 | 1,735 | 62,568 |
| 最长链条数 | 12,096,100,166,400 | 377,204,217,096,960 |

两列的“最长”指各自图内的最大长度。删除坐标后，原图中较短的链可能成为新图最长链。余图另有 [2713 条坐标两两不交的 25 项链](../curvature-refute/Disjoint.txt)。因此在已经删除上述 1171 个坐标的前提下，若继续以删点方式破坏全部 25 项链，至少还需删除 2713 个不同坐标。此数只给出这一输入上的下界。

### 哪些点对能接在同一条最长链上

取 S 为原图点对总数，A、B 分别为 L≥a 和 R≥b 的点对数，J 为同时达标数。在此样本上对所有 a,b≥1 且 a+b≤23 都有 SJ<AB。不能直接用独立或正相关来估计这两个条件的交集。对称深度 12 时不等号已经反向。

| 两侧各去掉的转移步数 | 双侧均达标的点对 | 可用于最长中段的点对 | 临界边 | 不计前后缀重数的不同最长中段 |
|---:|---:|---:|---:|---:|
|160|212262|161|176|68|
|175|70|16|12|6|
|176|6|6|0|6|
|177|0|0|0|0|

### 重放

在 [curvature-refute](../curvature-refute/) 目录运行以下命令。第一项使用 PowerShell 7、64 位 .NET，需数 GB 可用内存。第二项只依赖 Python 3.10+。

```powershell
pwsh -NoProfile -File ./depth.ps1
python -B verify.py
```

[DepthCheck.cs](../curvature-refute/DepthCheck.cs) 改编自本项目的 SparseInput、Lanes 和 Joint 程序。它重建两张图，核对两份完整临界状态表和原图的 [Histogram.txt](../curvature-refute/Histogram.txt)。[verify.py](../curvature-refute/verify.py) 独立试除见证的坐标与补数，核对每层后缀计数、临界边、中段去重、不同位置的接续不等式及 2713 条不交路径。临界表每行是终点项号、前一项、当前项、该状态的最长后缀数。仅运行 Python 不检查临界表的完备性。见 [图重算输出](../curvature-refute/depth.txt) 和 [见证检查输出](../curvature-refute/counts.txt)。这些数值证据均为程序检验，未在 Lean 中重放整张图。
