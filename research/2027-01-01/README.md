# GN54 · 2027-01-01 阶段增补

[上次发布版本](https://github.com/Kevinsonal-1/goldbach-gn54-gn55-partial-results/tree/8586c4cb49c291bf39c26fe2307abab3db8a8f6f) 的三个方向已完成阶段交接。本次仅补充以下研究，原有文件及验证记录可分别复现。两题的完整证明和反例均未得到。

| 研究方向 | 主要内容 | 证据范围 |
|---|---|---|
| [约瑟夫反向](josephus-refute/README.md) | 三种固定秩判据同时不足的输入，正向提出的交叉秩修正 | 4 个 Lean 模块，7 个实例的步长和秩复算 |
| [曲率链正向](curvature/README.md) | 恒定曲率根 5 的局部可容许性，多段接续和有限计数 | 9 个 Lean 模块，解析推导仅列研究问题 |
| [曲率链反向](curvature-refute/) | 双向剥离判据、删点后仍存在的长链、同一最长路径上的临界中段 | 5 个 Lean 模块，另行重算一个输入的两张图 |

### 复编边界

按[仓库根目录](../../README.md)准备 Goldbach Proofs `7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599` 的 Lean 环境。在 `upstream/lean` 运行下列命令。

```bash
lake env python3 -B -u ../../research/2027-01-01/replay.py
```

[复编日志](verification.txt) 记录 18 个文件的 LF 文本 SHA-256 和 68 处指定声明的公理检查。Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。各组使用新建目录，严格检查警告，不复用研究线生成的本地 olean。`MultiTree` 使用同组 `SharedWheel`，其余所选文件直接导入 Mathlib。有限计算的程序和输出分别见两题说明。由 `sha256sum -c SHA256SUMS` 可在本目录核验文件。

### 来源和局限

题目来自 [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)。延续[原有文献与作者说明](../SOURCES.md)，由 Kevinsonal-1 使用 OpenAI Codex 辅助研究、复核和整理。矩阵秩、对称消元、递推与图的最长路计算均为已有方法。本次报告它们在指定题目中的具体使用、失败实例与可复算证据，不主张全球优先。约瑟夫数值边界样本来自反向研究，三位交叉修正来自同项目正向研究。曲率链的双向统计和路径证书来自反向研究，正向研究提出同一条链的中段核对及局部同余论证。发布副本另外复算上述实例。上游许可见[原许可文本](../../UPSTREAM-LICENSE.txt)。
