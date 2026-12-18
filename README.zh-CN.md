# 固定维数下两个非负有理矩阵的严格稳定性

**李泽成** · 中国地质大学（北京） · [li_zecheng@email.cugb.edu.cn](mailto:li_zecheng@email.cugb.edu.cn)

**预印本** · [Zenodo](https://zenodo.org/records/25365620) · 2026 年 12 月 18 日 · [DOI 10.5281/zenodo.25365620](https://doi.org/10.5281/zenodo.25365620)

[论文 PDF](paper/main.pdf) · [LaTeX 源码](paper/main.tex) · [English](README.md) · [论文与 Lean 对照](audit/README.md) · [验证记录](audit/replay.txt)

给定有限个同阶有理矩阵，能否用一个算法判定它们的联合谱半径是否严格小于一？本文对 [OP-00162](https://clopen.solutions/OP-00162/) 给出否定答案。定理 1 固定三个有理矩阵 $A,B,C$，输入只有一个正的二进有理数 $t\le 1/2$。两个生成元 $A$ 和 $B+tC$ 都是非负幂零矩阵。每一种周期切换律都稳定，但不存在算法判定是否**所有**切换律都稳定。

## 形式化命题

| 问题 | Lean 声明 |
| --- | --- |
| 判定算法在合法输入上必须满足什么条件？ | [`StrictStability.OP00162`](lean/StrictStability/Problem.lean#L33) |
| 为什么这样的算法不存在？ | [`StrictStability.not_OP00162`](lean/StrictStability/Assembly.lean#L75) |
| 联合谱半径如何刻画切换稳定性？ | [`StrictStability.stable_iff_switching`](lean/StrictStability/Switching.lean#L91) |

[命题清单](preprint.toml)给出 OP-00162 对应的形式化结论。[证明导读](lean/FORMALIZATION.md)按论文前五节介绍构造，[对照指南](audit/README.md)列出第 6 节各条声明的源码位置。

## 用一个参数编码计算

对于每个补集可枚举的正整数集合 $S$，都能构造一组 $A,B,C$，使整个参数区间内的联合谱半径不超过一，且恰好在下列点取到一：

$$
\{t\in[0,1/2]:\widehat\rho(A,B+tC)=1\}=\{0\}\cup\{2^{-4^n}:n\in S\}.
$$

计算表记录程序的运行过程。折纸序列读取这张表，把首个标记层 $n$ 转换成间距为 $4^n$ 的标记。一个五维线性映射检验标记间距 $m$ 是否满足 $t=2^{-m}$。用 $S$ 编码不停机的情形，就得到一组固定的矩阵：对任意有理数 $0<\delta\le 1/2$，在 $(0,\delta]$ 中的正二进有理数上，判定严格稳定性都是 $\Sigma^0_1$-完全问题。

定理 2 给出一对 126 阶有理矩阵和一对 1764 阶严格正有理矩阵。两对矩阵的联合谱半径都等于一，但每个非空有限乘积的谱半径都小于一。对这两对矩阵，具有回归性的极值序列恰好都是折纸序列。

| 证明环节 | Lean 源码 |
| --- | --- |
| 两对折纸矩阵 | [识别定理](lean/StrictStability/SignedRecognition.lean) · [严格正矩阵](lean/StrictStability/PositiveRadius.lean) · [定理 2](lean/StrictStability/Assembly.lean#L52) |
| 局部约束如何表达计算 | [前缀搜索](lean/StrictStability/TableUniformSearch.lean) · [计算表编译器](lean/StrictStability/TableCompiler.lean) |
| 如何读取计算表 | [读取引理](lean/StrictStability/RestrictedReader.lean#L73) · [边的枚举](lean/StrictStability/GraphEnumeration.lean) |
| 如何检验标记间距 | [五维时钟](lean/StrictStability/Clock.lean#L103) · [临界集](lean/StrictStability/Marked.lean#L45) |
| 如何固定维数与矩阵 | [有效构造](lean/StrictStability/EffectiveConstruction.lean#L69) · [完全性](lean/StrictStability/Assembly.lean#L69) |

## 复现形式化验证

[源码快照 `e474b5c`](https://github.com/lang1lang1/jsr_independent/tree/e474b5cd48e00cbbf39df7e2f68a68cb203cb7cb) 包含 Zenodo 发布的论文 PDF 和对应的 Lean 证明。安装 Git 和 [Elan](https://github.com/leanprover/elan) 后，在仓库根目录执行：

```sh
lake exe cache get
lake build
lake env lean audit/Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v StrictStability
```

项目固定使用 Lean 和 Mathlib 4.35.0。[重放记录](audit/replay.txt)覆盖项目的 195 个模块。[54 项公理报告](audit/axioms.txt)只列出 `propext`、`Classical.choice` 和 `Quot.sound`。[Lean 项目说明](lean/README.md)介绍了各项检查的范围和归档结构。

## 编译论文

在 [paper/](paper/) 目录下将下列命令运行三遍，以解析交叉引用。插图和参考文献均包含在源码中。

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

使用 Python 3.11 或更高版本，在仓库根目录运行 `python package.py`，即可在 `dist/` 中生成 Lean 源码包、LaTeX 源码包和完整审阅包。
