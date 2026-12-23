# A Lower Bound for the Barnard–Steinerberger Constant `C_1c` (`410378195722515456620959705443425185743805 / 10^42`)

This directory contains a Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving
`C1cLB.c1c_lower_bound` for [`teorth/optimizationproblems` constant `1c`](https://teorth.github.io/optimizationproblems/constants/1c.html):

```lean
def AdmissibleC1c (C : ℝ) : Prop :=
  ∀ f : ℝ → ℝ,
    (∀ x, 0 ≤ f x) →
    Integrable f volume →
    (∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x => f x * f (x + t)) volume) →
    ∃ t ∈ Icc (0 : ℝ) 1, ∫ x, f x * f (x + t) ≤ C * (∫ x, f x) ^ 2

theorem c1c_lower_bound (C : ℝ) (hC : AdmissibleC1c C) :
    (410378195722515456620959705443425185743805 : ℝ) / 10 ^ 42 ≤ C
```

`Challenge.lean` defines `AdmissibleC1c` and states `c1c_lower_bound` with the single intentional Comparator placeholder `sorry` (with zero local imports). `Solution.lean` proves `c1c_lower_bound` without importing `Challenge.lean`.

## Provenance and Prior Bounds

The witness adapts the one-spike piecewise-polynomial lower-bound construction introduced by SeanSagait (`[Sag2026]`) and refined to a degree-28 one-spike piecewise polynomial by Peter Seelman (`[See2026-1c-lb]`). This formalization uses 15 pieces (one box spike approximating a point mass, thirteen degree-30 polynomials in shifted global coordinates with dyadic denominators, and one constant right tail) across 55 lag cells from pairwise breakpoint differences, certified via exact truncated-power (Beta-integral) convolution of derivative-jump representations and exact integer Möbius–Descartes positivity. No external code is reused. Note that the numerical margin over `[See2026-1c-lb]` is tiny ($+1.611 \times 10^{-40}$); the main contribution is the kernel-verified Lean 4.36.0 formalization itself.

Selected lower bounds on $C_{1c}$ (from `constants/1c.md`, December 2026; `*` marks limited independent verification):

| Reference | Lower bound | Margin vs. reference |
| :--- | :--- | :--- |
| `[Sag2026]` (Nov 2026) | $0.41037819572251545662095970544338484\ldots$ | $+4.034 \times 10^{-32}$ |
| `[See2026-1c-lb]` (Dec 2026) | $0.41037819572251545662095970544342518574364386^*$ | $+1.611 \times 10^{-40}$ |
| **This formalization (Lean 4.36.0)** | **$410378195722515456620959705443425185743805 / 10^{42}$** | — |

## Proof Architecture

1. **Entry Points**:
   - `Challenge.lean` — Standalone specification (`C1cLB.AdmissibleC1c`, `C1cLB.c1c_lower_bound` with the single intentional Comparator `sorry`).
   - `Solution.lean` — Proves `C1cLB.c1c_lower_bound` from the piecewise-polynomial witness `fWitness`, exact mass evaluation, and autocorrelation lower bound across all `55` lag cells.
   - `AxiomAudit.lean` — Prints `#print axioms C1cLB.c1c_lower_bound`.
2. **Exact Integer Polynomial Arithmetic & Möbius–Descartes Soundness** (`C1cLB/PolyInt.lean`, `C1cLB/PolySound.lean`):
   - `pMobiusVca` and `vcaCheckRec` implement division-free Vincent–Collins–Akritas Möbius–Descartes positivity checks on arbitrary intervals over `Int`.
   - `mobiusVca_nonneg_on` and `vcaCheckRec_sound` prove soundness over `ℝ`.
3. **Truncated-Power Convolution** (`C1cLB/JumpConv.lean`, `C1cLB/JumpBridge.lean`):
   - `beta_integral_pow`, `integrable_tp_mul_tp`, and `integral_tp_mul_tp` evaluate the Beta convolution of truncated powers $(x - a)_+^p / p!$ and $(b - x)_+^q / q!$ over `ℝ`.
   - `integral_evalTpLeft_mul_evalTpRight` and `integral_pieceToU_eq_mass` link exact integer derivative-jump polynomials and scaled piece masses to Bochner integrals over `ℝ`.
4. **Certificate Data & Kernel Checks** (`C1cLB/CertData.lean`, `C1cLB/JumpCheck.lean`, `C1cLB/JumpTables.lean`, `C1cLB/FastOps.lean`, `C1cLB/LagData0.lean`–`C1cLB/LagData5.lean`, `C1cLB/CertPieceCheck.lean`, `C1cLB/CertLeftCum.lean`, `C1cLB/CertRightCum.lean`, `C1cLB/CertTableParity.lean`, `C1cLB/CertLag0.lean`–`C1cLB/CertLag6.lean`, `C1cLB/CertLagAll.lean`):
   - `CertData.lean` stores the 15-piece rational witness in shifted global coordinates (`xDen = 2^165`, `cDen = 2^172`) together with `tCertNum / tCertDen` and the 42-digit target ratio.
   - `JumpTables.lean` and `LagData0.lean`–`LagData5.lean` store the precomputed integer derivative-jump and per-cell lag tables; `CertTableParity.lean` certifies equality against the definitions in `JumpCheck.lean` and `FastOps.lean`.
   - `CertPieceCheck.lean` certifies endpoint ordering, piece degree bounds, Möbius–Descartes nonnegativity of all 15 pieces, breakpoint/lag sorting, derivative-jump length bounds, and the mass inequality `target * M^2 ≤ T_cert`.
   - `CertLeftCum.lean` and `CertRightCum.lean` certify that left-to-right and right-to-left cumulative derivative-jump sums reproduce every piece on its open interval and vanish outside the pieces.
   - `CertLag0.lean`–`CertLag6.lean` and `CertLagAll.lean` certify all 55 lag cells on `[0, 1]` and their transition links via `checkLagCellVcaFast` with depth bound `2`.

## Scope and Limitations

- `Solution.lean` and all modules under `C1cLB/` contain zero `sorry` and zero `native_decide`; `Challenge.lean` contains the single intentional Comparator `sorry` placeholder.
- The witness `fWitness` is set to `0` on the 17 breakpoints (a null set) for definiteness and nonnegativity.
- Offline scripts that produced the polynomial witness table are not included; Lean verifies all supplied integer tables directly in the kernel.

## Building

Requires Lean `v4.36.0` and the Mathlib revision pinned in `lakefile.toml`:

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

- `lake build` builds `Challenge` and `Solution` (`Challenge.lean` contains the single intentional Comparator `sorry` placeholder); `lake build AxiomAudit` prints the axioms of `C1cLB.c1c_lower_bound`.

## References

Citations and identifiers are listed in [`formalization.yaml`](formalization.yaml).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
