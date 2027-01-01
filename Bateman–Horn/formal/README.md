# Lean verification · 形式化范围

[English paper](../paper/Bateman-Horn-en.pdf) · [中文论文](../paper/Bateman-Horn-zh.pdf) · [Proofs](Transfer.lean) · [Axiom checks](Audit.lean) · [Recorded output](audit.txt)

The namespace is `CompositeBH`. The Lean file contains concrete arithmetic lemmas and a theorem on abstract sequences. It does not yet construct the three analytic hypotheses for the polynomial family.

命名空间为 `CompositeBH`。下表区分具体算术引理与抽象的极限传递步骤。论文将具体多项式组接入这三个分析假设的过程仍需形式化。

| Audited declaration | Checked claim | 论文对应内容 |
| --- | --- | --- |
| `product_pos_iff` | The product is positive exactly when all inputs of size at least two are composite. | 第 4 节，使用 `weight_prime` 和 `weight_composite` |
| `lift_eval` | Evaluation of `Polynomial.scaleRoots` at a scaled input | 第 6 节，零类代入 |
| `lift_root` | The auxiliary prime divides the lifted value exactly on the zero class. | 第 6 节，模辅助素数的根 |
| `lift_nonzero_class` | A branch with nonzero offset avoids that root. | 第 6 节，非零类 |
| `isolate_zero` | Subtraction of nonzero branches in a finite sum | 第 6 节，有限和恒等式，未含端点误差 |
| `row_recovery` | Highest coefficient of a product of linear factors recovered from distinct nodes | 第 6 节，任意阶插值 |
| `coeff_limit` | Convergence to zero at fixed nodes implies the same for the highest coefficient. | 第 6 节，系数的极限 |
| `transfer` | Equivalence of three vanishing assertions under the hypotheses below | 第 5 至 7 节，抽象极限传递 |
| `recover_bound` | Quantitative coefficient estimate for nodes separated by a fixed positive distance | 第 8 节，插值误差界 |
| `averaged_zero` | An eventual upper bound with a vanishing tail and arbitrarily small errors at unbounded cutoffs forces a nonnegative defect to vanish. | 第 8 节，从抽象误差界到零误差 |
| `spectral_threshold` | The scalar linear inequality giving the threshold $1/9$ | 第 10 节，未形式化外部谱比较定理 |

## Instantiation of the abstract statements · 抽象假设的含义

For the intended application, $S$ indexes a family of admissible tuples of fixed degrees. The symbols $P,A,B$ in Lean represent the paper's three statistics **after subtraction of their proposed limiting constants**. The predicate `Generated` allows a finite linear combination with convergent coefficients, separate index maps tending to infinity, and an additive remainder tending to zero.

在具体应用中，$S$ 是固定次数向量的可容许多项式组族，$P,A,B$ 都已减去相应的预言常数。`Generated` 允许有限线性组合，每项可沿不同的趋于无穷的指标取值，系数有有限极限，余项趋于零。

1. **`FromFibres`** — Enumerate the cofactor vectors. Truncate the centred weighted contributions at $K\le X^{1/8}$. The missing estimates are summable domination, generation from the prime statistics for each fixed vector, and the vanishing remainder. 需要把第 2 至 5 节的局部常数、筛界与逐项计数接入形式化证明。
2. **`LiftData`** — Use the difference of the empirical and local polynomials divided by the product of the degrees. Its coefficient of degree $r$ is the centred $B$. The branch identities must still supply the evaluations in terms of $A$. 需要形式化第 6 节的样本替换误差和局部积分恒等式。
3. **`Siftable`** — Approximate the centred $P$ to any prescribed eventual accuracy by sequences generated from $B$, with the modulus held fixed. 需要形式化第 7 节的同余类分解与两侧尾界。

The theorem `transfer` proves the implication cycle using these three hypotheses. The proof employs dominated convergence for series, interpolation and a triangle inequality. No assumption is declared as a global axiom.

## Reproduction · 复核

Run from the repository root with Lean and Mathlib v4.36.0. 在仓库根目录中执行。

```sh
lake update
lake exe cache get
lake build
lake env lean formal/Audit.lean
```

The first line of `audit.txt` records the local compiler version. The following lines are the output of the 11 `#print axioms` commands. They report only `propext`, `Classical.choice` and `Quot.sound`. This audit concerns the stated Lean declarations. It cannot validate the unstated number-theoretic instantiations.

公理报告首行是编译器版本，后面是 11 项声明的公理依赖。该报告只覆盖实际写出的 Lean 命题。论文中的定理 1、5、6 均未完成端到端形式化。
