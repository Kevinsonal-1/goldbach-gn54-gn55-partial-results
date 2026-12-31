# GN53 与 GN54 正向研究增补

2027 年 1 月 1 日。Kevinsonal-1 使用 OpenAI Codex 辅助推导、编写 Lean、核验和整理。**两题均未解完。** 本目录公开阶段性源码和复核方法，不是研究台验收记录。这里的“已核”指项目文件经过 Lean 编译和所列公理查询，未做外部同行评审。

| 读者的问题 | 直接入口 | 结论的范围 |
|---|---|---|
| 每个充分大的偶数都能取到什么？ | [固定带候选数](gn53/Optimal/Apply.lean) · [候选定义](gn53/Chen/Chen.lean) | 一个素数加一个至多含两个素因子的数，另有位置和因子限制 |
| 任意删去至多一半候选后呢？ | [多组选择 robust](gn53/Family/GroupsJoint.lean) · [参数](gn53/Prune/ReserveJoint.lean) | 组间也互素，环距在各组内部成立 |
| 如果有任意冲突边？ | [平均选锚定理](gn53/Rank/AverageDegree.lean) · [全模分离](gn53/Rank/BridgeWords.lean) | 同余池上的有限定理，已核的冲突项为 Δd³ |
| 约瑟夫余图怎样从奇偶得到计数？ | [证明导读](josephus/README.md) · [合并证明](josephus/MatrixPartial.lean#L7218) | 核空间交叉项提供确定性下界，未证明总能达标 |

## GN53 的逐点结论

[原题讨论 #17079](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/17079) 要求真双素数。记 N=2^k，N≤n<2N 且 n 偶，D=⌊2N/(32(k+1))⌋。下列解析结论适用于**所有充分大的 k**，没有推出从 k=20 起逐个成立。

1. **供给。** `GN53.ChenGrid.fixed_window` 和 [two_population](gn53/Optimal/OptimalTwo.lean) 给出 |keep| ≥ D / (128000 (k+1)²)。首项 p 为 (4D,5D] 内的素数。补数 n−p 大于 1、平方自由，按重数至多有两个素因子，每个素因子 ℓ 满足 ℓ⁸≥n。这是陈氏加权筛与转换法的应用，使用外部 Bombieri–Vinogradov 库。
2. **保半。** 任取 B⊆keep，2|B|≥|keep|。`GN53.Slots.Joint.robust` 从同一 B 中选出 2^⌊k/100⌋ 组，每组 d 个首素数。所有位置共享一个补数因子层 j∈{1,2} 和一个首素数余类。任意两个不同位置的补数互素，包括跨组的位置。对**每一组**和**每个**整数 r≥N，每槽取 0、p 或 r−p，任意两个不同字的和模 r 后的圆周距离至少 k。没有把不同组拼成一个更长的字。
3. **槽数。** 令 h=⌊⌊log₂⌊log₂ k⌋⌋/2⌋，s=⌊log₃⌊N/(16384(k+1)⁴)⌋⌋。上项取 d=s+⌊log₃⌊h²/48000⌋⌋。另见 [loss_four](gn53/Slots2/Strong.lean) 的显式界。对实际模 n、允许至多两个因子的宽松定义 [twoMax](gn53/Optimal/RatioTwo.lean)，[optimal_two_rate](gn53/Optimal/OptimalTwo.lean) 证明沿任一最终合规的 n(k)，最大槽数除以 k 趋于 log₃2。这里的最大值与加强了位置、鲁棒性和跨组互素要求的最大值要区分。
4. **真素缺口。** 不能指定 j=1。[forced_core](gn53/Uniform/Force14.lean) 给出真素目标失败时中间因子组必须满足的流量与超额下界。还缺逐 n 的反向控制。[旧版例外集结果](../knapsack/README.md) 的真素结论仍允许例外。

## 可单独复用的冲突定理

固定整数 b≥2，B=b−1，k≥1，X≥2k。Q 是 [X,2X] 中同余模 k 的 m 个整数。把关系 C 的任一方向成立的不同点连边，最大度为 Δ。若

    m > 26624 B² b^d       且       m ≥ 32 B Δ d³，

则可选 d 个不同且互不相邻的 xᵢ。对所有 r≥2BdX+k，全部 b 进制字的加权和 Σ fᵢxᵢ 模 r 后两两环距至少 k。选点同时适用于所有这些 r。证明分两步，[average_degree](gn53/Rank/AverageDegree.lean) 给出有界系数分离，[full_circle](gn53/Rank/BridgeWords.lean) 将其用于两字之差。可只用 Mathlib 复核这一组依赖。

[SharpGreedy](gn53/Sharp/SharpGreedy.lean)、[LinearEnds](gn53/Ends/LinearEnds.lean)、[SlopeEnds](gn53/Phase/SlopeEnds.lean) 和 [Screened](gn53/Screen/Screened.lean) 各自只证明文件所列假设下的局部步骤。它们不证明更低的冲突指数、最优阈值或更强的固定窗损失系数。未核验的整篇手稿不在本目录。

## 如何复核

[来源及许可](SOURCES.md) · [模块、依赖、SHA-256 与公理查询](modules.json) · [上游兼容记录](ant.json) · [复核程序](replay.py)

本轮 GN53 独立复编 248 份项目文件，含沿用的 6 份旧版依赖，577 项公理查询。约瑟夫独立复编 1 份合并文件，210 项查询。合计 787 次，包含重复引用和上游声明，不按新定理数量解释。所列输出均至多使用 propext、Classical.choice、Quot.sound。此次使用已编译的 Mathlib 和 40 个 ANT 依赖，未重新编译这两套上游。复核程序另支持从固定源码重建所需 ANT 部分。

使用 Python 3.10+、Lean 4.36.0 和 [Goldbach Proofs 7c91a6c](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599) 的 lean 目录，按[根目录环境说明](../../README.md)准备 Mathlib。保留本档案的相对目录。以下从该上游 lean 目录执行，令 ARCHIVE 指向本页所在目录。首条只校验文件、静态依赖及已记录的查询，不调用 Lean。

```sh
python "$ARCHIVE/replay.py" --upstream .
lake env python "$ARCHIVE/replay.py" --run josephus
lake env python "$ARCHIVE/replay.py" --run sparse
lake env python "$ARCHIVE/replay.py" --run robust
lake env python "$ARCHIVE/replay.py" --run all
```

每条命令单独使用临时目录。只想复编全部内容时使用最后一条即可。可另传 `--gate` 指定本地 Python 编译包装器。源文件哈希按 LF 行尾计算。旧版 Base8 沿用已发布的修改归属注释，与原审计文件只差该行注释。两份同名 Grid 分别进入独立搜索路径，程序逐个检查传递依赖中没有同名模块重叠。不要把全部文件放入同一目录或当成一个命名空间导入。ANT 是研究用额外依赖，GN53 冻结模板未许可这些额外导入。这里没有向平台提交整题。
