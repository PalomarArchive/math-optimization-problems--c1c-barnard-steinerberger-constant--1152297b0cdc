# Lean Proof of `C_1c <= 0.41076715` for the Barnard–Steinerberger Constant

We prove `AutocorrelationC1c.autocorrelation_upper_bound` in `Solution.lean`: for every nonnegative Lebesgue-integrable function $f : \mathbb{R} \to \mathbb{R}$, there exists $t \in [0, 1]$ such that $x \mapsto f(x)\,f(x + t)$ is integrable and

$$\int_{\mathbb{R}} f(x)\,f(x + t)\,dx \le \frac{8215343}{20000000} \left(\int_{\mathbb{R}} f(x)\,dx\right)^2.$$

## Background and Prior Bounds

The optimal coefficient in the inequality above (replacing $8215343/20000000$ by $C$) is constant `1c` ($C_{1c}$) in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/1c.html).

- **R. C. Barnard and S. Steinerberger (2020)** (`[BS2020]`, [doi:10.1016/j.jnt.2019.07.001](https://doi.org/10.1016/j.jnt.2019.07.001), Theorem 2): introduced $C_{1c}$ and proved $C_{1c} \le 0.411$.
- **J. Madrid and J. P. G. Ramos (2021)** (`[MR2021]`, [doi:10.3934/cpaa.2020271](https://doi.org/10.3934/cpaa.2020271), eq. (1.2) and Theorem 4.1): wrote the test-function threshold $\frac{1}{2(1 + \theta_0)} \approx 0.4107674881894$ (where $\theta_0 = -\min_x \frac{\sin x}{x} \approx 0.2172336$) and proved $\|(\widehat{\phi})_+\|_1 \ge \frac{1}{2(1 + \theta_0)}$ for smooth nonnegative even test functions supported in $[-1, 1]$ with integral $1$.
- **N. Kravitz (2021)** (`[K2021]`, [doi:10.4064/aa200903-12-1](https://doi.org/10.4064/aa200903-12-1), Theorems 1.2 and 3.1): related generalized difference sets to the continuous autocorrelation problem and gave a construction of admissible step functions.
- **B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025)** (`[GGSTW2025]`, [arXiv:2511.02864](https://arxiv.org/abs/2511.02864)): list $C_{1c}$ as Problem 6.6, eq. (6.3).
- **Lower bounds**: `[Can2026]` ($0.4103780000^*$) and `[Sag2026]` ($0.410378195$) are tracked on [`constants/1c.md`](https://github.com/teorth/optimizationproblems/blob/main/constants/1c.md). This repository formalizes only the upper bound.
- **Sonny (2026)** (`[Son2026]`, [doi:10.5281/zenodo.24730598](https://doi.org/10.5281/zenodo.24730598)): introduced the periodized nonlinear rank-1 spike–background duality method on $\mathbb{T}_{L_0}$ with a four-region certificate verified with Python and Arb, plus auxiliary Lean checks, reporting the candidate upper bound $16430687/40000000 = 0.410767175^*$.

As of 2026-12-15, the `teorth/optimizationproblems` table marks Sonny's bound with an asterisk `*` pending independent verification; this formalization is unreviewed. Adapting `[Son2026]`'s framework, this formalization proves the periodization bridge and a 7-region degree-24 certificate in Mathlib; the bound is $1/40000000 = 2.5 \times 10^{-8}$ below `[Son2026]` and approximately $3.38 \times 10^{-7}$ below the Madrid–Ramos test-function threshold $1/(2(1+\theta_0))$ of `[MR2021, Theorem 4.1]`.

## Proof Overview

1. **Rational trigonometric tables and certificate checks (`TrigTables`, `Pass2Table`, `CurvatureTablesA/B`, `CurvatureTables`, `TaylorTrig`, `GridTrigSoundness`, `Pass2Verification`, `RegionCheckCore`, `RegionShard0`–`RegionShard6`, `RegionCheckAll`)**:
   - Proves alternating Taylor bounds for $\sin$ and $\cos$ on a 1,536-point full-circle grid with spacing $\delta = \pi/768$ (384 first-quadrant steps stored explicitly at scale `10^12`, accuracy $\le 4 \times 10^{-9}$) plus anchors at the rational frequency `freqX0 = 4493409458 / 10^9` (which approximates the positive minimizer of $\operatorname{sinc}$, with `thetaZero` defined as $-\sin(\texttt{freqX0})/\texttt{freqX0}$) and `2 * freqX0 * paramS`.
   - Checks the 128-subinterval Pass-2 exclusion table from $0.176$ (below `jTauLower = 0.176231340`) to $0.40369$.
   - Checks seven degree-24 dual region certificates covering $[0.40369, 0.44800]$ (endpoints `40369, 40419, 40519, 40769, 41369, 42369, 43569, 44800` divided by $10^5$): one shard file per region (`RegionShard0`–`RegionShard6`), each checking six 64-cell chunks (384 half-circle cells of width $\pi/384$) at both region endpoints.
2. **Continuous curvature and duality gap soundness (`CurvatureSoundness`, `EnvelopeSoundness`)**:
   - Lifts the 384-cell discrete checks to pointwise bounds on $[0, \pi]$ (extended to all $\theta$ by evenness and $2\pi$-periodicity) for the curvature $-x_0^2 \phi_R''$ and penalized duality lower bound (`regionNegPhiDD_on_cell`, `regionG_penalized_lower`).
   - Bounds the weighted window integral `regionWExt` and quadratic dual norm `regionN2`, proving a strictly positive conservative duality gap (`region_duality_gap_strict`) at each region's left endpoint (minimum conservative gap $\approx 1.90 \times 10^{-4}$ on region 0) and extending across each region by monotonicity.
3. **Periodization bridge onto $\mathbb{T}_{L_0}$ (`PeriodizedDensity`, `PeriodizationBridge`)**:
   - Periodizes a unit-mass counterexample $g \ge 0$ onto $D = (-L_0/2, L_0/2]$ ($L_0 = 2\pi/x_0$) via `construct_periodized_density`, obtaining $F$ whose real-valued circular autocorrelation $G$ satisfies $G = M W + H$ almost everywhere with $W = \texttt{doubleWindow}$ and nonnegative residual $H \ge 0$. The residual $H$ obeys the first-harmonic Fourier deficit identity $\int_D H(t)(1 - \cos(x_0 t))\,dt + \bigl|\int_D F(u) e^{i x_0 u}\,du\bigr|^2 = \Delta$, where $\Delta = 1 - 2M(1 - \sin(x_0)/x_0)$.
4. **Two-pass spike localization (`PeriodicWrapping`, `ConcentrationBounds`, `ConcentrationExclusion`)**:
   - Integrates against the trapezoidal window (`paramR = 443/100000`, `paramAlpha = 67/200`, `paramS = 269/20000 = 0.01345`, `paramRho = 21/12500`), excludes low and intermediate masses via Pass 1 and Pass 2, and proves `localize_spike_mass`: a translated periodized density concentrates spike mass $a \in [0.40369, 0.44785]$ in $[-S, S]$ with second central moment bound $2a \int_{-S}^{S} (u - \mu_S)^2 F(u)\,du \le 5413 / 10^9$.
5. **Window quadrature and nonlinear duality contradiction (`WindowQuadrature`, `DualityContradiction`)**:
   - Proves $|\phi_R| \le 1$ and constructs the flat-top modified test kernel `extTestKernel`, which replaces the trigonometric polynomial $\phi_R$ by $1$ on wrapped shifts of magnitude at most $2S$ (twice the spike radius) and keeps $\phi_R$ elsewhere. Evaluating the bilinear form against `extTestKernel` yields the exact spike–spike contribution $a^2$ (`bilin_spike_background_split`), while integrating `extTestKernel` against the doubled window supplies the upper side of the strict duality gap (`corr_extTestKernel_upper`). Combining second-order Taylor cancellation on $[-S, S]$ with Fourier quadrature and the degree-24 weighted quadratic inequality on $(-L_0/2, L_0/2] \setminus [-S, S]$ derives `periodized_density_contradiction` from `region_duality_gap_strict` in the region containing $a$.
6. **Main theorem and axiom audit (`Solution`, `AxiomAudit`)**:
   - Handles the zero-integral case directly, normalizes positive-integral functions, and proves `AutocorrelationC1c.autocorrelation_upper_bound`. `AxiomAudit.lean` prints the theorem's axiom dependencies.

## Verification, Scope, and Building

Toolchain: Lean 4.36.0 with Mathlib v4.36.0 (29 `.lean` files total; `Solution.lean` transitively imports the 26 proof modules and does not import `Challenge.lean`).

- **Integrability of the witness**: Shifts with divergent nonnegative correlation are handled as $+\infty$ via `lintegral` in `PeriodizationBridge`, with no $L^2$ assumption on $f$; the conclusion explicitly requires integrability of $x \mapsto f(x)\,f(x+t)$ at the exhibited shift.
- **Axioms and `sorry`**: `Solution.lean` and its 26 local proof modules contain no `sorry` or `native_decide`; discrete table and region checks use `decide`. The main theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- **Certificate verification vs. generation**: Offline scripts generated the rational tables and dual certificates (`TrigTables`, `Pass2Table`, `CurvatureTablesA/B`); generation scripts are not included, and correctness relies solely on the Lean kernel checks.
- **Checksums and Comparator**: `SHA256SUMS.txt` covers the 36 files in `upper-bound-lean/` other than itself. Comparator configuration is provided in `comparator.json`.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

The default build includes `Challenge.lean`, whose single intentional Comparator `sorry` placeholder emits one expected warning.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
