# An Upper Bound for the Barnard–Steinerberger Constant (`C_1c`)

We prove in Lean 4.36.0 (`Mathlib v4.36.0`) that for every nonnegative Lebesgue-integrable function $f : \mathbb{R} \to \mathbb{R}$, there exists a shift $t \in [0, 1]$ such that $x \mapsto f(x)\,f(x + t)$ is integrable and

$$\int_{\mathbb{R}} f(x)\,f(x + t)\,dx \le \frac{8215343}{20000000} \left(\int_{\mathbb{R}} f(x)\,dx\right)^2,$$

giving $C_{1c} \le 8215343 / 20000000 = 0.41076715$ ([`teorth/optimizationproblems` entry `1c`](https://teorth.github.io/optimizationproblems/constants/1c.html)).

The proof adapts Sonny's nonlinear duality argument on the periodized circle (`[Son2026]`, [doi:10.5281/zenodo.24730598](https://doi.org/10.5281/zenodo.24730598)), formalizing the measure-theoretic periodization bridge and a 7-region degree-24 certificate in Mathlib.

- Proof overview, prior bounds, modeling scope, and build instructions: [`upper-bound-lean/README.md`](upper-bound-lean/README.md)
- Main theorem: `AutocorrelationC1c.autocorrelation_upper_bound` (`upper-bound-lean/Solution.lean`)
- Comparator configuration: [`upper-bound-lean/comparator.json`](upper-bound-lean/comparator.json)

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
