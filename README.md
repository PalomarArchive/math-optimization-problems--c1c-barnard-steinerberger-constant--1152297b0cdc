# Bounds for the Barnard–Steinerberger Constant (`C_1c`)

This repository contains two Lean 4.36.0 (`Mathlib v4.36.0`) formalizations for [`teorth/optimizationproblems` entry `1c`](https://teorth.github.io/optimizationproblems/constants/1c.html):

- **Upper bound ([`upper-bound-lean/`](upper-bound-lean/))**: proves `AutocorrelationC1c.autocorrelation_upper_bound`, giving $C_{1c} \le 8215343 / 20000000 = 0.41076715$ (`upper-bound-lean/Solution.lean`; see [`upper-bound-lean/README.md`](upper-bound-lean/README.md)).
- **Lower bound ([`lower-bound-lean/`](lower-bound-lean/))**: proves `C1cLB.c1c_lower_bound`, giving $C_{1c} \ge 410378195722515456620959705443425185743805 / 10^{42}$ (`lower-bound-lean/Solution.lean`; see [`lower-bound-lean/README.md`](lower-bound-lean/README.md)).

The upper-bound proof adapts Sonny's nonlinear duality argument on the periodized circle (`[Son2026]`, [doi:10.5281/zenodo.24730598](https://doi.org/10.5281/zenodo.24730598)); the lower-bound proof adapts the one-spike piecewise-polynomial framework of `[Sag2026]` and `[See2026-1c-lb]` with exact truncated-power (Beta-integral) convolution.

`SHA256SUMS.txt` at the repository root covers all tracked files except itself; each subpackage maintains its own `SHA256SUMS.txt`.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
