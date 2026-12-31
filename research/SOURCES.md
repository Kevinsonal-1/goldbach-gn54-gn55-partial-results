# 文献对照、代码来源与改动说明

检索与对照截至 2026-12-31（UTC+8）。这里的“本次贡献”表示相对于下列来源，本仓库具体完成的工作。已有结果可能通过改换参数或组合得到相近推论。检索不能证明全球优先权，预印本也不等于同行评议结论。下文不主张全球首次、最优常数或独占性。

## GN53 · 三个容易混同的问题

**一、指定区间中的加权表示数。** D. I. Tolev 的 [The binary Goldbach problem with arithmetic weights attached to one of the variables](https://arxiv.org/abs/0903.3128)（[期刊](https://doi.org/10.4064/aa142-2-6)）引理 1 是尤其接近的先例。它对模数求和，允许取首素数子区间和余类的最大值，对目标 n 求绝对误差和，节省任意固定对数幂。区间的最大值在 n 求和之外。

为何这会影响优先性判断？保留模数 1，令总体尺度 X=2N，先选定一个对整档 n 都适用、长度 D 约为 X/log X 的首素数区间，例如 (4D,5D]。对充分大的 X 和 n∈[N,2N) 中的偶数，整数配对项为 D，奇异因子有正下界。加权表示数低于主项一半的每个 n 都贡献至少常数倍 D 的绝对误差。于是这类 n 至多为 O_A(X²/(D log^A X)) 个。每个表示的对数权重至多 log² X，由此再做分窗计数，有理由预期同型的数量级结论。这里是依据已发表引理的纸面对照，未把 Tolev 当作 Lean 公理。也不能将引理的误差直接除以任意小的 W，声称每个指定短窗都成立。

本次工作的着力点是把表示数的门槛、位置限制、三进选点和全部三选函数的双边环距连起来，并用现有 Lean 圆法基础给出明确的例外集和成功窗数。`common_positive` 的同一窄窗固定比例与 `short_windows` 的逐目标多窗具有不同的量词。

**二、小素数的计数分布。** Wren Aquila 在 2026-12-14 预印本 [Small prime summands in binary Goldbach representations, v1](https://hexagonmath.org/pdf/2612.01859v1) 的定理 1 研究首素数不超过 c log X log log X 的表示数。任意固定 c>0 和固定 r≥0，恰有 r 个表示的偶数占正比例，包括 r=0。该文还有较大截断下的几乎处处估计。Kenrui Lin 的 [Asymmetric Binary Goldbach with a Logarithmically Small Prime](https://doi.org/10.5281/zenodo.24652278) 定理 3 也研究几乎所有目标上的累积加权计数。由两个端点处的 o(M) 误差相减，通常不能直接控制宽度只有 M/(k+1) 的差分。

本仓库不把“小首素数可能缺失”或“几乎所有目标可表示”本身作为创新。`long_progression` 给出同一档中的显式长等差数列和统一小素数空窗。正比例结论不自动给出这组指定长度和公差的参数，长等差数列也不自动给出正比例。

**三、同余覆盖和加性独立。** Artyom Radomskii 的 [Additive complements to the primes and large gaps between Romanoff numbers, v3](https://arxiv.org/abs/2610.14127v3) 引理 3.1 和第 4 节与小素数乘积模数上的平均和移位覆盖密切相关。P. Candela 与 H. A. Helfgott 的 [On the dimension of additive sets](https://doi.org/10.4064/aa167-1-5) 是加性独立集的相关背景。这里使用有界系数、系数和为零的仿射版本以及环距约束。贡献范围限于给出的定量构造、与本题的结合及其形式化。CRT、按三进位分叉及筛法都是已有工具。

## GN54 · 约瑟夫与曲率链

* 约瑟夫递推可参见 L. Halbeisen 和 N. Hungerbühler，[The Josephus problem](https://doi.org/10.5802/jtnb.204)。[zerofancy 的讨论 #11867](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11867) 已报告首档 [262144,524286] 的最小值 33。本次给出扩展检验、保留重数的筛后图、同一素因子命中数的分界例子、有序因子限制和条件证书。图论计数与中国剩余定理本身属于基础工具。
* B. Green 与 T. Tao 的 [Linear equations in primes](https://doi.org/10.4007/annals.2010.171.1753) 和 T. Tao 与 J. Teräväinen 的 [Quantitative bounds for Gowers uniformity of the Möbius and von Mangoldt functions](https://doi.org/10.4171/JEMS/1404) 是线性形式计数的参照。后者定理 1.6 的参数依赖需要保留。固定形式数与复杂度的估计不能直接换成随 k 增长的整条链，更不能省去对每个指定 n 的要求。D. Koukoulopoulos 的 [Primes in short arithmetic progressions](https://doi.org/10.1142/S1793042115400035) 是平移法的相关背景。本次公开的是针对曲率转移的等价判据、拼接与损失估计、有限证书。未把解析路线的设想作为定理。
* `examples.py` 的 64 位素性检查使用前十二个素数为底的强伪素数检验。范围依据 J. Sorenson 和 J. Webster，[Strong pseudoprimes to twelve prime bases](https://arxiv.org/abs/1509.00864)。这项数值重放与 Lean 的公理检查分别记录。

## Lean 上游作者与修改范围

题目来自 [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)。本仓库的选取、修改、实验与文字由 Kevinsonal-1 使用 OpenAI Codex 辅助完成。下列上游材料保留原有署名，适用的 [Apache License 2.0 全文](../UPSTREAM-LICENSE.txt) 随附。文件中的更细出处亦应保留。

* [qubyyang，FixedEvenGoldbachMultipleIntervalUpperSieve](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/dda406fbf72247e1a506a3d6dd9c02ddeba81407/lean/Conjectures/Goldbach/FixedEvenGoldbachMultipleIntervalUpperSieve.lean)，源文件 SHA-256 `e77585cc2f11f8ba8aa86e147449303182af5d9cb7433e22dc9a383cd22d0f55`。`Seventh`、`Family`、`Log` 复用了筛法前缀，并将末段论证适配到 H≥√N 与任意正偶数 m。其基础包括 `CentralSieveUpper` 和 [OpenAI openai/math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6)。
* [SaladDay，EstermannAlmostAllPolylog，#3615](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ac41bbe8ac44ac9c837f8f04ea7d082446efbba5/lean/Conjectures/Goldbach/EstermannAlmostAllPolylog.lean)，源文件 SHA-256 `75f5a5116112cba5344220d099f497e66618df419ead6ba0b26f6369e2fe9a22`。`Base8` 为摘取并闭合命名空间的解析前缀。`Cross8`、`Narrow8` 修改了随后部分，使用不同的起点和正阈值，后者还缩短区间。`Eighth`、`Short8`、`Transfer8` 接入 GN53 的组合论证并处理相应推论。
* 上述解析材料还继承了 [DFQDZZ #316](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/316)、[XianWu18 #207](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/207)、[wzhxzkk #203](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/203) 和 [#153](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/153)、[TranswarpDrive #158](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/158)、[Clrs17 #138](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/138) 以及 OpenAI 的 [PrimeGaps](https://github.com/openai/math/tree/f5702854040e97fa7675c21ba37a9608f5f92dd3/lean/OAI/NumberTheory/PrimeGaps) 和 [EgyptianFractions](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions) 等工作。引用这些工作不表示上游作者审阅或认可本次改动。
