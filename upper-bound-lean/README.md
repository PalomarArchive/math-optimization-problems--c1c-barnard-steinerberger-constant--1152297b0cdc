# Barnard-Steinerberger Autocorrelation Constant Upper Bound (`C_1c <= 41075343 / 100000000`)

This directory contains a Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving
an upper bound for [`teorth/optimizationproblems` constant `1c`](https://teorth.github.io/optimizationproblems/constants/1c.html):

```lean
theorem AutocorrelationC1c.autocorrelation_upper_bound (f : ℝ → ℝ)
    (hf_int : Integrable f)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x : ℝ => f x * f (x + t)) ∧
      (∫ x : ℝ, f x * f (x + t)) ≤ autocorrBound * (∫ x : ℝ, f x) ^ 2
```

where `autocorrBound = 41075343 / 100000000 = 0.41075343`.

## Provenance and Prior Bounds

- **Doubled-circle periodization**: Builds on the doubled-circle $\mathbb{T}_{2 L_0}$
  periodization, parabolic bump window, and four-rectangle opposite-lift variance
  cancellation introduced by Peter Seelman ([See2026-1c], 2026, $0.4107585^*$),
  the Pythagorean-tangent duals and cosine-window bathtub curvature bounds of
  Abdul Rahim Iqbal ([Iqb2026v], 2026, $0.4107535^*$), and the multi-band
  doubled-circle refinements of Nakul Tiruviluamala ([Tir2026-1c], 2026, $0.410755^*$;
  [Tir2026-1c-v2], 2026, $41075347 / 100000000 = 0.41075347^*$).
- **This formalization**: Supersedes the author's prior single-period formalization
  `[Du2026-1c]` (`8215343 / 20000000 = 0.41076715`, `PALOMAR-2026-12-19-000095`),
  using frequency $\omega = 4.4939095$, a degree-36 nonnegative cosine kernel,
  10 degree-36 Pythagorean-tangent dual Bernstein certificates, 15 doubled bands,
  and 13 coarse bands in a 7-step top-down contradiction cover.

Selected upper bounds on $C_{1c}$ (from the `1c` catalog, December 2026; `*` marks
limited independent verification; this formalization is likewise unreviewed):

| Reference | Upper bound | Margin vs. reference |
| :--- | :--- | :--- |
| Barnard–Steinerberger (2020, `[BS2020]`) / `[MR2020]` | $1 / (2(1 + 	heta_0)) pprox 0.4107675$ | $-1.41 	imes 10^{-5}$ |
| G. Du (2026, `[Du2026-1c]`, Lean 4.36.0) | $8215343 / 20000000 = 0.41076715$ | $-1.372 	imes 10^{-5}$ |
| Peter Seelman (2026, `[See2026-1c]`) | $821517 / 2000000 = 0.4107585^*$ | $-5.07 	imes 10^{-6}$ |
| Nakul Tiruviluamala (2026, `[Tir2026-1c]`) | $82151 / 200000 = 0.410755^*$ | $-1.57 	imes 10^{-6}$ |
| Abdul Rahim Iqbal (2026, `[Iqb2026v]`) | $821507 / 2000000 = 0.4107535^*$ | $-7.0 	imes 10^{-8}$ |
| Nakul Tiruviluamala (2026, `[Tir2026-1c-v2]`) | $41075347 / 100000000 = 0.41075347^*$ | $-4.0 	imes 10^{-8}$ |
| **This formalization (Lean 4.36.0, unreviewed)** | **$41075343 / 100000000 = 0.41075343$** | — |

## Proof Architecture

1. **Entry Points**:
   - `Challenge.lean` — Standalone statement of `AutocorrelationC1c.autocorrelation_upper_bound`
     and `autocorrBound` (contains the single intentional Comparator `sorry` placeholder;
     not imported by `Solution.lean`).
   - `Solution.lean` — Reduces any nonnegative integrable `f` to a normalized
     doubled-period density (`construct_doubled_density`) and derives a contradiction
     from `doubled_density_false`.
   - `AxiomAudit.lean` — Prints the axioms of `AutocorrelationC1c.autocorrelation_upper_bound`.
2. **Trigonometric and Bernstein Kernel Primitives**:
   - `AutocorrelationC1c/TrigCore.lean`, `AutocorrelationC1c/TrigData.lean` — Alternating
     Taylor enclosures for $\cos/\sin$, Chebyshev recurrences, Pythagorean tangent
     inequalities, cubic rectangle bounds, and certified rotation/mode-cap tables at
     $\omega = 4.4939095$.
   - `AutocorrelationC1c/BernsteinCert.lean` — Verified integer Chebyshev-to-monomial
     conversion, affine reparametrization, Bernstein basis bounds, and de Casteljau
     bisection verification.
3. **Doubled-Period Analytic Reduction**:
   - `AutocorrelationC1c/DoubledPeriod.lean`, `AutocorrelationC1c/DoubledAnalytic.lean` —
     Periodization on $\mathbb{T}_{2 L_0}$, parabolic bump convolutions $T_1, T_2$,
     peak centering (`exists_centered_peak`), variance bounds, and parabolic smoothing.
   - `AutocorrelationC1c/DoubledLift.lean`, `AutocorrelationC1c/DoubledMaster.lean`,
     `AutocorrelationC1c/DoubledClosure.lean` — Bathtub curvature inequality,
     phase-spreading lower bound, dual guard bound, four-rectangle cross-energy
     elimination (`doubled_energy_master_ineq`), and doubled/coarse band contradiction
     theorems.
4. **Certificate Data and Top-Down Contradiction Cover**:
   - `AutocorrelationC1c/CertData.lean`, `AutocorrelationC1c/CertCheck.lean`,
     `AutocorrelationC1c/CertVerify.lean` — Degree-36 cosine kernel, 44-entry trig table,
     10 dual Bernstein certificates, 15 doubled bands, 13 coarse bands, `decide +kernel`
     checks, and the 7-step top-down contradiction proof `doubled_density_false`.

## Scope and Limitations

- `Solution.lean` proves the multiplicative inequality
  `∫ f(x) f(x + t) dx ≤ (41075343 / 100000000) * (∫ f(x) dx) ^ 2` for every nonnegative
  integrable `f : ℝ → ℝ`; for nonzero `f`, dividing by `(∫ f)^2 > 0` yields the catalog
  ratio bound `C_{1c} ≤ 41075343 / 100000000`.
- `Solution.lean` and all modules in its import closure contain zero `sorry` and zero
  `native_decide`; `Challenge.lean` contains the single intentional Comparator `sorry`
  placeholder. `comparator.json` and `AxiomAudit.lean` provide Comparator configuration
  and axiom-inspection entry points.
- Offline optimization scripts that produced the kernel, dual, and band tables are not
  included; Lean verifies the supplied integer tables directly in the kernel.

## Building

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

`lake build` compiles `Solution` and `Challenge` (emitting a warning for the intentional
`sorry` placeholder in `Challenge.lean`).

## References

Citations and identifiers are listed in [`formalization.yaml`](formalization.yaml).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
