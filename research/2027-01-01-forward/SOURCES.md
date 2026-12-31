# 归属、文献与核验边界

本批由 Kevinsonal-1 使用 OpenAI Codex 辅助完成。研究来自 [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 的 GN53 平衡模背包及 GN54 约瑟夫最后两席。沿用[上批来源清单](../SOURCES.md)和原文件中的署名。没有把编译等同于同行评议，也不声称全球首创。以下文献用于对照证明方法和优先性，不是 Lean 中另加的公理。

## 哪些方法已有先例

* 陈景润的 1+2 定理、加权筛和转换法是直接背景。[Yingjie Li 与 Yingchun Cai (2011)](https://doi.org/10.1007/s11401-011-0645-4) 的定理 1.1 已研究首素数不超过 n^0.945 的逐点定量结论。[Runbo Li 的预印本 v7](https://arxiv.org/abs/2309.03218v7) 定理 1.2 另给参数版本，不能未经一致性证明就取随 n 变化的指数。本档案把具体的 (4D,5D]、平方自由和最小因子要求接入选槽，不把 1+2 或筛法本身视为新发现。真双素均值的直接先例见 [Tolev](https://arxiv.org/abs/0903.3128) 和上批对照。
* [Tian Xia 的 Lemma 2.1](https://doi.org/10.5281/zenodo.25387349) 已用二进赋值、多尺度和共同锚点处理普通独立集。[Erdős #963](https://www.erdosproblems.com/963) 和 [Shkredov](https://doi.org/10.1016/j.disc.2024.114077) 给出问题与术语背景。这里研究三选、受限候选池、统一模数和互素的共同实现。冲突选择另可对照 [Glock 与 Sudakov](https://arxiv.org/abs/2003.01683) 的独立横截集研究。
* [#963 的 ENERGY.md](https://github.com/1337isnot1337/solved-conjectures/blob/bc0b7980d26fc82e14d8769ededc439f14eea40c/results/erdos-963-dissociated-subsets/ENERGY.md#L105-L115) 已有 16 阶能量、抽样及熵估计，[PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/bc0b7980d26fc82e14d8769ededc439f14eea40c/results/erdos-963-dissociated-subsets/PROOF.md#L28-L100) 已有随机标记及分层。固定带尺度的必要损失应对照 [Chakraborty 附录 A.1](https://arxiv.org/abs/2612.41269) 和 [Korsky](https://arxiv.org/abs/2606.24139)。本批仅按 Lean 中实际通过的命题及其假设列出能量与分离组件。
* GN54 的秩不等式、二元线性代数与雅可比符号均为标准工具。新增工作是将计重步长的余图边界、奇偶读出、核方向的交叉测试和分组下界连接起来。此前已报告的反向样本仍归[原报告](../2027-01-01/josephus-refute/README.md)。

## 源码和修改

1. 以 [固定上游 7c91a6c](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599/lean) 为环境。[lixiang90 的迁移项目](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599/lean/Migrated/lixiang90/AnalyticNumberTheory-Lean) 提供 ANT 和 Bombieri–Vinogradov。上游 [Apache 2.0 许可](LICENSE) 随附。ant.json 以 LF 行尾记录 40 份源文件的改前、改后指纹、说明行及 7 处兼容行替换。复现从固定版源码生成，不分发编译二进制。本批使用预先构建的 antlib，未将该库的重建计入项目复核数。
2. [Base9](gn53/9/Base9.lean) 修改本项目原重心研究 Pointwise14 的筛法，调整禁类、分段及损失参数。[Bilinear](gn53/Join11/Bilinear.lean) 等文件沿用 lixiang90 的 Type II 分析，修改系数假设以处理有界行与对数有界列。后续模块分别处理筛供给、加权转换、算术分层和三选分离。原注释中的 antsrc/LICENSE 对应本目录的 LICENSE。
3. 六份既有第八轮依赖从 [旧目录](../knapsack/) 直接读取。SaladDay 的 EstermannAlmostAllPolylog、Clrs17 的 Parseval、OpenAI 的 PrimeGaps 和 EgyptianFractions 等上游归属详见[原清单](../SOURCES.md)。[RootEuler](gn53/Root/RootEuler.lean) 摘改 qubyyang 的 [FixedEvenGoldbachMultipleIntervalUpperSieve](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/dda406fbf72247e1a506a3d6dd9c02ddeba81407/lean/Conjectures/Goldbach/FixedEvenGoldbachMultipleIntervalUpperSieve.lean)，保留欧拉乘积及对数矩估计，调整导入和命名空间。适用的[上游许可](../../UPSTREAM-LICENSE.txt)与各文件作者注释均保留。
4. 约瑟夫 MatrixPartial 包含旧版正向推导，新增的是在此基础上的结果。单个文件名、查询次数或代码行数均不表示独立新定理的数量。
