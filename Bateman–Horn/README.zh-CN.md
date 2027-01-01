# 只在合数上取正值的除数权与 Bateman–Horn 猜想

[中文论文](paper/Bateman-Horn-zh.pdf) · [English paper](paper/Bateman-Horn-en.pdf) · [English README](README.md) · [形式化说明](formal/README.md)

By ChatGPT(6.3Astra) Human(Trivial137)

**研究预印稿 v0.1 · 2027-01-01 · 部分结论已用 Lean 形式化**

如果一个权重在所有素数上都为零，它的均值还能保留多少素数分布信息？本文用多项式代换和插值给出一组等价判据。Bateman–Horn 猜想本身的渐近式仍待证明。

## 论文的主张

固定多项式个数、次数向量以及任意一个实参数 $\lambda>0$。对 $m\ge 2$，用 $\tau(m)$ 表示正除数个数，$P^+(m)$ 表示最大素因子。定义

$$
U(m)=\frac{2}{\tau(m)\log m}\sum_{a\mid m}\log a\,\log(m/a),
\qquad W_\lambda(m)=U(m)e^{-\lambda U(m)}.
$$

每个断言都针对**给定次数向量下的所有可容许多项式组**。取极限时，先固定每一组多项式的系数，再对 $X<n\le 2X$ 取均值。第 2 节由联合局部赋值定义各个常数。

| 记号 | 研究的对象 | 章节 |
| --- | --- | --- |
| P | Bateman–Horn 同时取素数值的计数 | 1、7 |
| A | 只有所有分量均为合数时才取正值的乘积权 $\prod_i W_\lambda(f_i(n))$ 的均值 | 1、4–5 |
| B | 余因子乘积 $K(n)=\prod_i f_i(n)/P^+(f_i(n))$ 的负幂均值 | 1、6–7 |
| E | 沿一列趋于无穷的筛选界，变换后多项式的加权平均误差趋于零 | 8 |
| T | 受维数成本和两个算术格点条件约束的三阶张量逼近 | 9–10 |

定理 1 和定理 5 给出全族的 **P ⇔ A ⇔ B ⇔ E**。关键步骤是用 $r+1$ 个辅助素数恢复多项式的最高次项系数，再用固定模数筛选出素数元组。反向推导需要变换后的多项式。单独验证一个固定多项式的 A，一般不能直接套用这条等价定理。

**A ⇒ T** 用到 Parseval 等式。逆向比较以 [Arithmetic tensor geometry](https://mathcommunity.github.io/oai-math-revised/papers/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) 的定理 1.1 为前提。该外部输入只用于定理 6。第 11 节计算了 $n^2+1$ 在 $\lambda=1$ 时的预言常数。

## 如何复核

[Lean 源码](formal/Transfer.lean) 检验了具体除数权的支集、辅助素数换元、插值、误差界的部分推导，以及带明确假设的抽象极限传递定理。筛上界、联合局部积分及具体数论序列满足三个抽象假设的论证仍是纸面证明。详见[形式化范围](formal/README.md)和[公理报告](formal/audit.txt)。

请在包含 `lakefile.toml` 的目录中运行命令。有限样本检查使用 Python 3.10 或更新版本，仅依赖标准库，请保留断言检查。

```sh
python3 checks/verify.py
```

安装 [elan](https://github.com/leanprover/elan) 后，可用以下命令复核 Lean 证明。首次下载依赖需要网络。

```sh
lake update
lake exe cache get
lake build
lake env lean formal/Audit.lean
```

随附的公理报告使用 Lean 4.36.0 和本地 Mathlib v4.36.0 缓存生成。[自动检查配置](.github/workflows/verify.yml) 会运行有限样本检查，并把 Lean 输出与保存的公理报告逐项比较。尚未在 GitHub 托管环境实际运行。

## 重新排版

两种语言使用同一份[论文正文](paper/main.tex)和[排版定义](paper/style.tex)，分别由两个入口选择语言。需要 GNU Make、XeLaTeX、Latin Modern、Noto Serif CJK SC 和 Noto Sans CJK SC 字体。Debian 或 Ubuntu 可安装 `texlive-xetex`、`texlive-latex-extra`、`lmodern`、`fonts-noto-cjk` 等包。

```sh
make -B papers
```

压缩包已附矢量图。若要重绘，安装 ReportLab 与 DejaVu Sans 后运行 `make figure`，再重新编译论文。

## 公开前说明

本稿由人工智能辅助起草，尚未经过独立同行评审，不主张首创性，未指定作者和授权许可证。建立独立 GitHub 仓库时，把解压目录中的**全部内容**放在仓库根目录，保留隐藏的 `.github/` 目录。
