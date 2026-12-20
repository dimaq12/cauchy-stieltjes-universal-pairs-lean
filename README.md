# Universal exponent pairs for products of generalised Cauchy–Stieltjes transforms, and a negative answer to a question of Batty, Gomilko and Tomilov on fractional power conjugation

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25460599.svg)](https://doi.org/10.5281/zenodo.25460599)

Paper (`45` pp.) and complete unconditional Lean 4 formalisation by Dmitry Serikov (`dmitry.serikoff@gmail.com`).

## Contents

- `paper/cauchy_stieltjes_universal_pairs_complete.pdf` (`paper/cauchy_stieltjes_universal_pairs_complete.tex`, `paper/references.bib`): self-contained manuscript (`45` pages) with an exact bijective dictionary to all `632` public Lean declarations.
- `CauchyStieltjesUniversalPairs/` (`12` proof modules), `CauchyStieltjesUniversalPairs.lean`, and `AxiomAudit.lean`: standalone Lean 4 library built on Lean `v4.36.0` and Mathlib `v4.36.0`.
- `scripts/verify_cauchy_stieltjes_universal_pairs.py` and `scripts/cauchy_stieltjes_universal_pairs_verification.json`: deterministic numerical illustration stand (`33/33` checks passing).

## Main results (100% unconditional)

For $\alpha > 0$, let $\mathcal{M}^+_\alpha(\mathbb{R})$ denote the class of nonnegative Borel measures $\mu$ on $\mathbb{R}$ satisfying $\int_{\mathbb{R}} (1 + |\tau|)^{-\alpha}\,d\mu(\tau) < \infty$, and let

$$\mathcal{C}_\alpha[\mu](z) = \int_{\mathbb{R}} (z - \tau)^{-\alpha}\,d\mu(\tau), \qquad z \in \mathbb{C} \setminus \mathbb{R},$$

be the two-sided generalised Cauchy–Stieltjes transform of order $\alpha$ (principal branch). Motivated by the fixed-measure product question in §8.2 of Gomilko and Tomilov (*J. Anal. Math.* **155** (2025), no. 1, 103–163), call a pair of positive orders $(\alpha_1, \alpha_2) \in (0, \infty)^2$ **universal** if for **every** $\mu_1 \in \mathcal{M}^+_{\alpha_1}(\mathbb{R})$ and **every** $\mu_2 \in \mathcal{M}^+_{\alpha_2}(\mathbb{R})$ there exists $\nu \in \mathcal{M}^+_{\alpha_1+\alpha_2}(\mathbb{R})$ such that $\mathcal{C}_{\alpha_1}[\mu_1]\,\mathcal{C}_{\alpha_2}[\mu_2] = \mathcal{C}_{\alpha_1+\alpha_2}[\nu]$ on $\mathbb{C} \setminus \mathbb{R}$. Quantifying over the full weighted classes is essential: for restricted classes (two finite measures, two measures supported in a common half line, or one compactly supported measure), product representability already holds at every pair of positive orders.

We prove unconditionally (`UniversalPairs.universal_pairs_iff`, `UniversalPairs.universal_pairs_eq`) that

$$(\alpha_1, \alpha_2) \text{ is universal} \iff \alpha_1 + \alpha_2 < 1 \quad\text{or}\quad (\alpha_1, \alpha_2) \in (2\mathbb{N}_+)^2.$$

| Result | Mechanism | Lean module(s) |
|---|---|---|
| Universality for $\alpha_1 + \alpha_2 < 1$ across the full measure classes | Interior Euler–Beta probability kernel and sector cone bound $\cos((\alpha_1+\alpha_2)\pi/2)$ | `BetaKernel`, `PositivityBelowOne` |
| Universality on the even lattice $(2\mathbb{N}_+)^2$ across the full measure classes | Spatial hybrid of the interior Euler kernel and two exterior algebraic rays (after polynomial subtraction of degree $N - 2$) | `EvenLatticePositivity` |
| Stieltjes–Perron uniqueness modulo polynomials of degree $< N - 1$ at **every real order** $N > 0$ | Harmonic Poisson inversion at integer orders; one differentiation under the integral sign plus one vertical Euler–Beta ray integral to reduce fractional orders without distribution theory | `UniquenessModuloPolynomials`, `FractionalReduction` |
| Exclusion of $\alpha_1 + \alpha_2 > 1$ outside the corner triangles attached to $(2\mathbb{N}_+)^2$ | Exact trigonometric sign classification against homogeneous half-line power-law measures | `SignClassification`, `PowerLawExclusion` |
| Exclusion of the critical line $\alpha_1 + \alpha_2 = 1$ | Elementary Kac–Krein-free proof and formalisation of logarithmic mass divergence along the positive imaginary axis (cf. Gomilko–Tomilov 2025, Thm. 7.10 and Ex. 7.13) | `BoundaryLineOne` |
| Exclusion of every non-lattice point in the corner triangles $(2m_1 - \delta_1, 2m_2 - \delta_2)$, $0 < \delta_1 + \delta_2 < 1$ | Homogeneous left measure paired with a bi-infinite lacunary right measure; closed-form Taylor subtraction, simple-pole residue $-\binom{\alpha_1 - 2}{2m_1 + 2m_2 - 2} < 0$, two-sided tail bounds, and fixed-$(a,b)$ / large-$\lambda_0$ assembly | `CornerWitnessConstruction`, `CornerTriangleElimination`, `UniversalPairs` |
| Negative resolution of the open question of Batty–Gomilko–Tomilov (*Adv. Math.* **308** (2017), 896–940, following Prop. 3.3(2) and Ex. 3.10) on fractional power conjugation for $\alpha \in (1/2, 1)$ | $f(x) = 1 - e^{-x}$ is a Bernstein function while $x \mapsto f(x^{99/100})^{100/99}$ is not, certified in the Lean kernel by a $9 \times 9$ integer-cleared Hankel quadratic form at $x = 6$ | `PowerConjugationObstruction` |

## Building and auditing the Lean 4 library

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`AxiomAudit.lean` runs `#print axioms` on all `632` public declarations across the `12` proof modules. Every declaration (and every private/auxiliary constant in the compiled environment) depends solely on a subset of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` occurrences of `sorry`, `0` custom axioms, and `0` uses of `native_decide`.

## Running the numerical stand

```bash
python3 scripts/verify_cauchy_stieltjes_universal_pairs.py
```

Requires Python 3 with `mpmath`. The script is deterministic apart from wall-clock timings, writes `scripts/cauchy_stieltjes_universal_pairs_verification.json`, and exits with status `0` when all `33` checks pass. None of the Lean proofs depends on the numerical stand.

## Licence

Apache-2.0 (`LICENSE`).
