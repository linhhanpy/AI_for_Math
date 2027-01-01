# Composite-supported divisor weights and the Bateman–Horn conjecture

[English paper](paper/Bateman-Horn-en.pdf) · [中文论文](paper/Bateman-Horn-zh.pdf) · [中文说明](README.zh-CN.md) · [Lean verification](formal/README.md)

By ChatGPT(6.3Astra) Human(Trivial137)

**Research preprint v0.1 · 2027-01-01 · Partial Lean formalization**

How much information about prime values survives in a weight that vanishes at every prime? The manuscript gives an equivalence for a **family** of polynomial tuples. The prime-value asymptotic itself remains open.

## Main statements

Fix the number and degrees of the polynomials and one real $\lambda>0$. Work with all admissible tuples of those degrees. For $m\ge 2$ let $\tau(m)$ count its positive divisors and $P^+(m)$ be its largest prime factor. The weight is

$$
U(m)=\frac{2}{\tau(m)\log m}\sum_{a\mid m}\log a\,\log(m/a),
\qquad W_\lambda(m)=U(m)e^{-\lambda U(m)}.
$$

All limits in the paper are taken for **fixed polynomial coefficients**, with $X<n\le 2X$. Section 2 defines the constants using joint local valuations. The proof does not assume a uniform rate across the family.

| Assertion | Object being tested | Location |
| --- | --- | --- |
| P | Bateman–Horn count of simultaneous prime values | §§1, 7 |
| A | Mean of $\prod_i W_\lambda(f_i(n))$, supported on all-composite tuples | §§1, 4–5 |
| B | Mean of $K(n)^{-\lambda}$, where $K(n)=\prod_i f_i(n)/P^+(f_i(n))$ | §§1, 6–7 |
| E | Small weighted average of limiting errors along an unbounded sequence of sieve cutoffs | §8 |
| T | Approximation of a three-way Fourier tensor with a dimension cost and two arithmetic grids | §§9–10 |

Theorems 1 and 5 give **P ⇔ A ⇔ B ⇔ E** over the family. Section 6 recovers a leading coefficient from $r+1$ dilations. Section 7 recovers the prime count by a fixed-modulus sieve. For one isolated tuple, the converse can require information about other tuples.

The implication **A ⇒ T** uses Parseval. The reverse direction assumes Theorem 1.1 of [Arithmetic tensor geometry](https://mathcommunity.github.io/oai-math-revised/papers/Arithmetic-tensor-geometry-December-11-2026/paper.pdf). This input is confined to Theorem 6. Section 11 computes the conjectured constant for $n^2+1$ at $\lambda=1$.

## Verification

The [Lean source](formal/Transfer.lean) checks concrete properties of the divisor weight and the auxiliary-prime transformation, interpolation and an abstract theorem on the three centred statistics. The sieve estimates, joint local laws and their application to the abstract hypotheses are proved on paper. See the [scope and assumptions](formal/README.md) and [axiom report](formal/audit.txt).

Run these commands from the directory containing `lakefile.toml`. Use Python 3.10 or later without optimization. The finite checks need only the standard library.

```sh
python3 checks/verify.py
```

With [elan](https://github.com/leanprover/elan) installed, fetch the pinned Lean and Mathlib release and check the Lean proofs.

```sh
lake update
lake exe cache get
lake build
lake env lean formal/Audit.lean
```

The initial dependency download needs network access. The included audit was produced with local Lean 4.36.0 and cached Mathlib v4.36.0. The [workflow](.github/workflows/verify.yml) runs the finite checks and compares Lean's axiom output with the recorded report. Its presence does not establish a successful hosted run.

## Rebuild the PDFs

Both versions share [one source](paper/main.tex) and [one style file](paper/style.tex). The two drivers select the language. Use GNU Make, XeLaTeX, the Latin Modern fonts and Noto Serif CJK SC and Noto Sans CJK SC. On Debian or Ubuntu the relevant packages include `texlive-xetex`, `texlive-latex-extra`, `lmodern` and `fonts-noto-cjk`.

```sh
make -B papers
```

The vector figure is included. To redraw it, install ReportLab and DejaVu Sans, then run `make figure` before rebuilding the papers.

## Publication status

This AI-assisted draft has not been independently peer reviewed. It makes no priority claim. The release leaves authorship and licensing unspecified. No proof of the Bateman–Horn asymptotic is claimed. For a standalone GitHub repository, put the **contents** of the extracted folder at the repository root, including `.github/`.
