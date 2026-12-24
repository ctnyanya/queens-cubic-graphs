# 每个三正则图都能用皇后摆出来

[English](README.md)

**题目。** 画一张图，每个点恰好连 3 条线。能不能把每个点换成棋盘上的一个皇后，让“两个皇后互相攻击（同一横线、竖线或斜线）”正好等于“两点之间有线”？

Erich Friedman 在 [Math Magic 2005 年 8 月](https://erich-friedman.github.io/mathmagic/0805.html)提出这个问题，并猜测答案总是“能”；Geoff Exoo 验证了 14 个点的全部三正则图。在图绘制领域，同一个问题是用四个基本斜率的 *slope parameter*：Mukkamala 与 Pálvölgyi 在 [*Drawing cubic graphs with the four basic slopes*](https://arxiv.org/abs/1106.1973) 结尾问三正则图的 slope parameter 是不是 4；此前已知上界是 7（Keszegh、Pach、Pálvölgyi、Tóth，*Cubic graphs have bounded slope parameter*；另见 [arXiv 1009.4641](https://arxiv.org/abs/1009.4641) 第 7 节）。

**答案。**

> **每个有限三正则图都能用皇后摆出来**，而且可以做到任意三个皇后不在同一条攻击线上。

所以每个最大度不超过 3 的图，slope parameter 都至多为 4，用四个基本斜率就能实现。

![题目与例子](images/explain.zh.png)

## 证明的思路

1. **先定方向，再定位置。** 给每条线指定横、竖或两种斜线中的一个方向，同一点的三条线方向不同。满足这些方向的摆法组成一个线性空间；只要“不该对齐的两点被迫对齐”在整个空间上都不发生，取一个一般的点就是合格摆法（Lean 验证）。
2. **被迫对齐就是力的平衡。** 两点被迫对齐，等价于能在线上放一组力，除这两点外处处平衡。三个不同方向的力要平衡，只能全为零或全不为零，所以这组力会铺满一整片区域，而这片区域里每个圈的某个“绕圈比值”都必须是 1（Lean 验证）。
3. **绕圈比值的公式。** 每个点对比值的贡献只取决于该点三条线的颜色，有一张 4×3 的小表（Lean 验证）。由此：一个圈伸出去的线只要横竖和斜都有，只改它自己的线，就能让比值里 2 的幂次为正，比值就不是 1（Lean 对任意长度的圈都验证了，包括这样的改色一定做得到）。
4. **3-连通、点数 ≥ 20 的图。** 找三个不相交的圈，用欧拉回路给其余的线分类，使每个圈伸出去的线两类都有，再把三个圈都变得“比值不为 1”。去掉任意两点，至少剩一个这样的圈，于是不会被迫对齐。这一步全部有 Lean 验证，包括用 Moore 界找出三个圈、以及找出这种着色。
5. **点数 ≤ 18 的图。** 45 982 张连通图全部用计算机检查，两种方法不共用代码。
6. **连通度低的图。** 沿桥、2-边割、梯子、三角形切开，用六个粘合引理拼回去；由 K₄、K₃,₃ 构成的例外小块用明确的皇后摆法处理。

完整证明见 [`PROOF.zh.md`](PROOF.zh.md)（[英文版](PROOF.md)）。

## 哪些是新的

**不是新的。** Mukkamala 与 Pálvölgyi（2011）证明每个三正则图都能用四个基本斜率画出来，但允许不相连的点对齐，所以没有回答这个问题。Friedman 的页面上有许多小图的具体摆法，作者有 Dave Langers、Daniele Degiorgi、Geoff Exoo 等。

**据我们所知是新的。** 定理本身；“应力”的表述与每点因子表；3-连通情形的构造；18 个点以内全部三正则图的计算机验证。

## 现状

- 证明、程序与 Lean 文件由 Anthropic 的 AI 模型 Claude 应仓库主人的要求完成。
- **尚未经过任何数学家审阅。** 整个证明已在 Lean（含 Mathlib）里验证（`queens_all`：每个有限三正则图都能用皇后摆出），只有 18 点以内的计算机检查例外：它在 Lean 证明中是一个明确写出的假设（`BaseCase`），由两个独立程序完成。最需要审阅的是：Lean 里的陈述是否说的就是想要的意思（互相攻击、三皇后共线、三正则图的定义，以及假设 `BaseCase`），以及计算机检查本身。欢迎指正，请开 issue。
- 2026 年 12 月 23 日在网页、arXiv、GitHub 与 Math Magic 上查过，没有找到更早的解答；这不排除未公开或未被收录的工作。

## 文件

| 位置 | 内容 |
|---|---|
| [`PROOF.zh.md`](PROOF.zh.md) | 证明（[英文版](PROOF.md)） |
| [`lean/`](lean/) | Lean 4 与 Mathlib：[`Core.lean`](lean/Core.lean)（有限的表），[`Dual.lean`](lean/Dual.lean)（对偶），[`Stress.lean`](lean/Stress.lean)（全有或全无、定理 2.4），[`Generic.lean`](lean/Generic.lean)（忠实 ⇒ 整数坐标的皇后摆法），[`LemmaA.lean`](lean/LemmaA.lean)（引理 A），[`Main.lean`](lean/Main.lean)（图上的引理 A；三个圈 ⇒ 皇后摆法），[`LemmaB.lean`](lean/LemmaB.lean)（引理 B，配合 `ColorB`、`KempeB`、`GoodB`），[`ThreeCyc.lean`](lean/ThreeCyc.lean)（三圈引理与定理 1，配合 `Cyc`、`Moore`、`Girth`、`TwoCyc`），[`GlueTri.lean`](lean/GlueTri.lean) 与其他 `Glue*.lean`（粘合引理 L1–L6），[`IndFinal.lean`](lean/IndFinal.lean)（主定理 `queens_all`）与 [`IndMain.lean`](lean/IndMain.lean)（定理 2）、其他 `Ind*.lean`（归纳）、[`D4.lean`](lean/D4.lean)（颜色对称）、[`Cert.lean`](lean/Cert.lean)（小坏块的证书），[`Count.lean`](lean/Count.lean)（早先的列表版计数） |
| [`verify/cert_modp.cpp`](verify/cert_modp.cpp) | 18 点以内的方法一：找着色，用模素数证书证明 |
| [`verify/exact_coords.py`](verify/exact_coords.py) | 方法二：精确有理数，整数坐标，逐对检查 |
| [`data/certs/`](data/certs/) | 4 到 18 点的着色（`graph6` 加颜色串）；K₄、K₃,₃ 不在其中，因为它们没有满足 (H) 的着色（它们的忠实着色见 `construct/gadgets.py`） |
| [`data/coords/`](data/coords/) | 6 到 18 点的皇后整数坐标（gzip） |
| [`construct/theorem1.py`](construct/theorem1.py) | 3-连通情形的构造程序 |
| [`construct/`](construct/) | 引理 A、例外小块、粘合引理与大图的检验程序 |
| [`images/`](images/) | 插图及画图脚本 |

## 自己检查

见[英文说明](README.md#checking-it-yourself)中的命令。

## 许可

[Apache-2.0](LICENSE)。
