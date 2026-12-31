# Goldbach · GN53–GN55 阶段研究档案

## GN53 与 GN54 正向增补 · 2027-01-01

[逐点 P₂、任意保半的多组互素选择与冲突定理](research/2027-01-01-forward/README.md) · [约瑟夫的核空间交叉下界](research/2027-01-01-forward/josephus/README.md) · [来源和许可](research/2027-01-01-forward/SOURCES.md)

## GN54 · 2027-01-01 阶段增补

[复核总览](research/2027-01-01/README.md) · [约瑟夫三种固定秩下界的失效样本与交叉修正](research/2027-01-01/josephus-refute/README.md) · [曲率链局部同余、双向深度和删点复算](research/2027-01-01/curvature/README.md)

## 三题五线 · 2026-12-31

[研究导读与复现](research/README.md) · [前人成果、优先性及代码归属](research/SOURCES.md) · [Lean 复编记录](research/verification.txt)

* [GN53 平衡模背包](research/knapsack/README.md)　同窗三选、长等差数列空窗与任意固定对数幂的例外集上界。
* [GN54 约瑟夫最后两席](research/josephus/README.md)　筛后图与有序因子、反例证书条件及有限检验。
* [GN54 素数曲率链](research/curvature/README.md)　长路判据与反向屏障、两个真链实例。

五题均按阶段成果归档。本次新增三题的证明边界、依赖和校验单独列在 research 目录。下文保留前两题的原有说明和复现方式。

## GN54 圆周弦长刚性与 GN55 三层张量秩

**阶段研究，两个原命题均未证明或反驳。** 本仓库记录可复用的 Lean 归约、有限证书和下一步需要解决的问题。未向 Goldbach 提交整题证明。研究与文档由 Kevinsonal-1 使用 Codex 辅助整理。

| 题目 | 建议先读 | 还缺什么 |
|---|---|---|
| [GN54 删除标签后的圆周弦长刚性](chord/README.md) | [几何与带权割的等价性](chord/Chord.lean) · [坏割的单行或单列异常](chord/Star.lean) · [算术条件](chord/Anchor.lean) | 排除每个指定偶数上的异常，保证真实素数标签量 |
| [GN55 三层列联表的实张量秩](tensor/README.md) | [共用投影的精确判据](tensor/Optimal.lean) · [单行任意非负回填](tensor/Stripe.lean) · [整数证书](tensor/row6.json) | 覆盖全部偶数的秩证书，或具体的低秩实分解 |

两题都使用 $n\ge65536$ 的偶数，以及使 $n-p$ 也是奇素数的奇素数 $p$。**两题的维度不同**。设 $D$ 为不超过 $n$ 的二进制位数的最大二幂，GN54 用 $D$，GN55 用 $D/2$。当 $p$ 与 $n-p$ 不同且均为奇素数时，二者分别作为标签计数。

## 验证范围

- [复编记录](verification.txt) 包含 18 个本地 Lean 模块和两个直接社区依赖。每个模块在新建的临时编译目录中按依赖顺序编译。GN55 有 121 处、GN54 有 56 处 `#print axioms`，检查输出仅含 `propext`、`Classical.choice`、`Quot.sound` 的子集。这是指定声明的检查数。
- GN55 两个独立 Python 验算器用整数重建素数表，核对 22 组矩估计和 5 张局部回填证书。Lean 核验一般性引理，Python 核验具体数值。
- GN54 的陈筛和 Vaughan 分解部分明确保留其前提。仓库没有假定 GRH，没有收入尚未核验的渐近推导。
- [SHA256SUMS](SHA256SUMS) 记录发布文件的 SHA-256。仓库文本统一用 LF。复编输出中的哈希也按 LF 计算。

<a id="replay"></a>
## 复现

需要 Git、Python 3.10 或更新版本及 [elan](https://github.com/leanprover/elan)。已有下述锁定环境的读者可以跳过下载。在本仓库根目录执行以下命令。示例使用 Bash，`upstream` 是单独下载的上游源码副本。

```bash
sha256sum -c SHA256SUMS
git clone --filter=blob:none --no-checkout https://github.com/CGandGameEngineLearner/goldbach-proofs.git upstream
git -C upstream checkout --detach 7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599
cd upstream/lean
lake exe cache get
lake env python3 -B -u ../../replay.py
```

在 Windows 上可把最后一行的 `python3` 改为 `python`。首次下载 Mathlib 缓存需要网络和足够磁盘空间。`replay.py` 从当前 Lean 项目读取锁定文件及两个社区模块，不写入它们的源码目录。每个源文件用 `lean -j1 -DwarningAsError=true` 编译，临时产物在进程结束后清理。

只检查张量数值时，无需安装 Lean。在本仓库根目录用未开启优化的 Python 运行以下命令。

```bash
cd tensor
python3 -B verify_batch6.py
python3 -B verify_row6.py
```

<a id="sources"></a>
## 题目、来源与许可

官方 Goldbach 研究台的两个题面按原文保留在 `Chord.Original` 和 `GN55.frozen` 中。下表给出官方 statement 字符串的 SHA-256。

| 研究台题号 | SHA-256 |
|---|---|
| [L-goldbach-gn54-circle-chord-erasure-rigidity](https://www.goldbach.tech/api/task?lemma=L-goldbach-gn54-circle-chord-erasure-rigidity) | `93fa70e20f0e1c1042f31f063a86e0e3e745ebfa443a0602597992949973f355` |
| [L-goldbach-gn55-latent-classes-commutator](https://www.goldbach.tech/api/task?lemma=L-goldbach-gn55-latent-classes-commutator) | `4c2ddc9d74f1d2b0246c427e0da8afacb7134fd8488e28324e8fa15e0ead3bee` |

使用 Lean 4.36.0 及 [Mathlib 固定版本](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。GN55 只依赖 Mathlib 和本目录的其他文件。GN54 的最后两个研究模块另用 [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599) 的两份社区模块。

- [ChenProgressionsNThirtieth.Core](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599/lean/Conjectures/Goldbach/ChenProgressionsNThirtieth/Core.lean) 提供陈筛候选集及权重。见 `chord/Rough.lean`。
- [VaughanHighExactSplit](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599/lean/Conjectures/Goldbach/VaughanHighExactSplit.lean) 提供反射补数上的精确分解。见 `chord/Anchor.lean`。

复现时从上游取原文件并校验哈希。以上两个研究导入不改变官方模板。上游的 [Apache 2.0 许可](UPSTREAM-LICENSE.txt) 随附，上游作者的归属见对应源文件及其历史。本文档与研究模块为独立整理的阶段成果，不代表平台验收或上游背书。
