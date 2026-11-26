# An Infinite Power-of-Two Generalization of Harborth's $H_8$ Configuration (Lean 4)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24564247.svg)](https://doi.org/10.5281/zenodo.24564247)

**Author:** Yifan Guo (郭祎璠)  
**ORCID:** [0009-0004-5698-0949](https://orcid.org/0009-0004-5698-0949)  
**DOI (v1.0.0):** [10.5281/zenodo.24564247](https://doi.org/10.5281/zenodo.24564247) (Concept DOI: [10.5281/zenodo.24564246](https://doi.org/10.5281/zenodo.24564246))  
**Email:** 1971618231@qq.com

## Overview

This repository provides a complete, zero-`sorry` Lean 4 (+ Mathlib `v4.36.0`) formalization of an explicit infinite family $A_t \subset \mathbb{R}^2$ ($t \in \mathbb{N}$) of $n = 2^{t+3}$ points in the Euclidean plane with **no three points collinear** such that **every point determines at most $n/2 - 1$ distinct distances** to the remaining points.

### Context (Erdős Problem #1082)

[Erdős Problem #1082](https://www.erdosproblems.com/1082) (originating from Szemerédi and Erdős [Er75f]) asks two questions for an $n$-point set $A \subset \mathbb{R}^2$ with no three collinear:

1. **Part (i) (still open):** Does $A$ determine at least $\lfloor n/2 \rfloor$ distinct distances in total?
2. **Part (ii) (stronger / pinned version, previously disproved):** Must there exist a single point $x \in A$ from which there are at least $\lfloor n/2 \rfloor$ distinct distances to $A \setminus \{x\}$?

Part (ii) was already refuted in the literature by Heiko Harborth's 8-point configuration $H_8$ (Erdős–Fishburn 1997; Fishburn 2002; formalized in Lean 4 by Google DeepMind's prover agent in Feb 2026) and by Xichuan & Stijn Cambie (Dec 2025), who found a 42-point counterexample and observed its odd-multiple family $n = 84m + 42$ with a fixed degree-3 radius ratio (42-point case verified in Lean 4 by `llllvvuu`).

**Contribution of this repository:**
- A new infinite **power-of-two** family $A_t$ ($|A_t| = 2^{t+3}$) directly generalizing Harborth's $H_8$ ($t = 0$), with genuinely new algebraic radii $r_t = \sqrt{1+\sin^2(\pi/2^{t+2})} - \sin(\pi/2^{t+2})$ of unbounded algebraic degree $2^{t+2}$ at each level $t$.
- A clean, self-contained algebraic proof of non-collinearity for all $t \ge 0$ via Eisenstein's criterion at $p = 2$, Gauss's lemma, and field norms modulo $4$ and $5$.
- The first zero-`sorry` Lean 4 formalization of the **asymptotic / eventually-true negation** (`not_erdos_1082_part_ii_eventually`) and the full infinite counterexample family (`erdos_1082_part_ii_infinite_counterexamples`).

## Repository Structure

| File | Description |
| :--- | :--- |
| `Erdos1082.lean` | Main theorems (`erdos_1082_part_ii_infinite_counterexamples`, `not_erdos_1082_part_ii`, `not_erdos_1082_part_ii_eventually`) |
| `Erdos1082/NumberTheory.lean` | Iterated Chebyshev polynomials $P_t$, Eisenstein irreducibility, mod 4 / mod 5 non-square proofs |
| `Erdos1082/FieldObstruction.lean` | Field decomposition and norm obstruction $r_t \notin \mathbb{Q}(2\cos(\pi/2^{t+2}))$ |
| `Erdos1082/Config.lean` | Concentric $2^{t+2}$-gon construction $A_t \subset \mathbb{R}^2$ and cardinality $|A_t| = 2^{t+3}$ |
| `Erdos1082/NonTrilinear.lean` | Polar chord determinant, parity exclusion of diameters, and `A_nonTrilinear` |
| `Erdos1082/Distances.lean` | Explicit distance cover and pinned bound `A_pinned_le` ($\le |A_t|/2 - 1$) |
| `AuditAxioms.lean` | Kernel axiom audit confirming only `[propext, Classical.choice, Quot.sound]` |
| `paper/main.tex` | Accompanying LaTeX note |

## Build & Verify

Requires Lean 4 `v4.36.0` (managed by `elan`):

```bash
lake exe cache get
lake build Erdos1082
lake env lean AuditAxioms.lean
```

## Citation

If you use or reference this formalization or note, please cite it via Zenodo:

```bibtex
@software{guo_2026_24564247,
  author       = {Guo, Yifan},
  title        = {{An Infinite Power-of-Two Generalization of Harborth's $H_8$ Configuration and a Lean 4 Formalization for Erd\H{o}s Problem \#1082}},
  month        = nov,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {v1.0.0},
  doi          = {10.5281/zenodo.24564247},
  url          = {https://doi.org/10.5281/zenodo.24564247}
}
```

## AI Assistance Disclosure

The counterexample search, proof drafting, and Lean 4 formalization were carried out with assistance from an AI system (Antigravity / Gemini). The author reviewed the problem statement, mathematical arguments, and formal definitions, and verified that the Lean 4 proof compiles with zero `sorry` and depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
