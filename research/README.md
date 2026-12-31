# 三题五线 · 阶段结果与证据索引

2026-12-31 23:30（UTC+8）研究快照。Kevinsonal-1 使用 OpenAI Codex 辅助研究、复核及整理。三道题都保留未解决的部分。本次没有向平台提交整题证明或反驳。

| 研究线 | 主要成果 | 读者应留意的限制 |
|---|---|---|
| [GN53 平衡模背包](knapsack/README.md) | 同一短窗内的三选构造，固定正比例，任意固定对数幂的例外集上界，显式长等差数列空窗 | 多窗成功的下标可以随 n 改变。尚未排尽例外 |
| [GN54 约瑟夫正向](josephus/README.md) | 计重图、筛后分量、同余及有序因子限制 | 尚未获得每个 n 的有效步长下界 |
| [GN54 约瑟夫反向](josephus-refute/) | 条件覆盖证书、k=47 分界与 k=46 双命中、全区间有限检验 | 双命中没有推翻原题。高三档仅查阈值 |
| [GN54 曲率链正向](curvature/README.md) | 秩与流判据、同路径选择、首个输入的真链 | 仍缺逐点估计 |
| [GN54 曲率链反向](curvature-refute/) | 几何屏障、前缀损失及分块证书条件，另有 63 项真链 | 未找到覆盖所有路径的反例证书 |

[前人成果和本次贡献](SOURCES.md) 单列解析数论、组合论和平台社区来源，尤其说明 Tolev 的均值引理和 Aquila 的小素数计数与本题的关系。

## 怎样使用这批结果

* **可进一步写成研究短文的主题**　GN53 的三进组合引理、从短窗计数到全三选环距的推导、共同窗与例外集两组定理，可以构成一个连贯的形式化研究课题。若用作学位论文核心，仍需导师独立评估原创性、作者贡献及学术规范。
* **可复用的技术引理**　约瑟夫的有序因子约束、筛后因子命中数及其边界，曲率链的判据和条件证书。须连同假设使用。
* **有限计算和研究笔记**　扫描范围、见证和实际例子分别标注。P₃、共同平移与解析加强仅列待核验问题，未作为证明收入。

## 复编与复算

按[仓库根目录](../README.md)的环境准备步骤取得 [Goldbach Proofs 固定版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599) 及缓存。Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，Python 3.10+。下列命令从本仓库根目录开始执行。

```bash
python3 -B research/examples.py
cd upstream/lean
lake env python3 -B -u ../../research/replay.py
```

指定 `--group knapsack` 可单独重放一组。每组使用新建的临时目录，按导入顺序重新生成本地 olean。每个文件单独调用 Lean，启用 `-j1 -DwarningAsError=true`。多个独立版本复用声明名，不能把目录下所有文件一起导入。`Base8 → Cross8 → Eighth` 和 `Base8 → Narrow8 → Short8 → Transfer8` 分别检查。其余文件按脚本列出的依赖处理。

[复编记录](verification.txt) 包括 28 个模块、369 处打印检查、源文件 LF 文本哈希及各处 `#print axioms` 输出。检查的声明仅依赖于 `propext`、`Classical.choice`、`Quot.sound` 的子集。`Base8` 作为依赖复编，没有单独的打印项。这是选定声明的审计，包含不同版本间的重复，不代表独立新定理数量。编译也无法替代对命题与原题一致性的人工审阅。

[数值例证](examples.py) 覆盖模背包和曲率链。[约瑟夫重放说明](josephus/README.md) 列出发布时全量重跑、抽查及沿用既有运行记录的不同范围。C 程序需另行编译。校验本目录时可在支持 sha256sum 的系统进入 `research` 运行 `sha256sum -c SHA256SUMS`。
