# Barnard-Steinerberger Autocorrelation Constant Upper Bound (`C_1c <= 41075343 / 100000000`)

Lean 4.36.0 formalization proving that for every nonnegative integrable function
`f : ℝ → ℝ`, there exists `t ∈ [0, 1]` such that `x ↦ f x * f (x + t)` is
integrable and `∫ f(x) f(x + t) dx ≤ (41075343 / 100000000) * (∫ f(x) dx)^2`
(`teorth/optimizationproblems` constant `1c`), located in
[`upper-bound-lean/`](upper-bound-lean/README.md).

## Building

```bash
cd upper-bound-lean
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](LICENSE).
