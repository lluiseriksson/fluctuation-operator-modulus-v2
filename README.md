# The Modulus: Fluctuation-Sector Operator Bounds, Zero-Threshold PSD Decay, Connected Cancellation, and Parity-Controlled Spectral Enclosures for the Coupled $\mathbb{Z}_2^L$ Transfer Slice

**AIRR.SCIENCE Record:** [`ARR-2026-1A7WS4SDF0894BPS`](https://airr.science/papers/ARR-2026-1A7WS4SDF0894BPS/) (Version 2)  
**Author:** Lluis Eriksson, Independent Researcher, Östersund, Sweden (`editor@airr.science`)  
**Licenses:** Code & Data: MIT (`LICENSE`) · Manuscript: CC-BY-4.0 (`LICENSES/MANUSCRIPT.md`) · Metadata: CC0-1.0

## Overview

Version 2 completely rebuilds `ARR-2026-1A7WS4SDF0894BPS` into a self-contained mathematical and machine-checked development featuring:

1. **Standalone Zero-Mathlib Lean 4.36.0 Formalization (52 Audited Declarations):**
   - `lean/ModulusCore.lean` (32 audited declarations): constructive rational ordered field `QField`, exact $(N+1)$-slice transfer-matrix dressing bridge for all $N \ge 0$ (including $N=0$), self-contained algebraic Perron geometric simplicity and strict separation $|\mu|<\lambda$, fluctuation-sector operator modulus `specGap < lam`, sharpness dichotomy at `specGap = 0` vs `> 0`, `IsGreatest` squared norm-ratio characterization, Bernoulli constructive algebraic threshold $N_0^{\mathrm{alg}}$, zero-threshold ($N_0=0$) PSD factor-2 sharpening, unconditional connected-covariance decay for arbitrary observables, and concrete rational indefinite witness $K_{\mathrm{neg}} = [[1,3],[3,1]]$.
   - `lean/CoupledZ2Slice.lean` (20 audited declarations): recursive Kronecker $\mathbb{Z}_2^L$ temporal kernel, Walsh--Hadamard diagonalization and Parseval identity, strict positive definiteness of $J_{L,p,q}$ and $K_{L,p,q,s}$ for all $L \ge 0$, zero-threshold coupled decay, uniform decoupled bound $\tanh\beta$, $\mathbb{Z}_2$ spin-flip vacuum evenness, automatic odd-observable orthogonality, Parity--Dirichlet variational lower bound, Frobenius--odd-trial strong-coupling lower bound, Harmonic-Mean Ostrowski Congruence Upper Bound, and complete all-rational $L=2$ witness $(p=7,q=4,s_+=4,s_-=1)$.
   - `lean/AuditAxioms.lean`: confirms 0 `sorryAx`, 0 `native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`.
2. **AST-Audited Zero-Float Python/SymPy Suite:**
   - `src/ast_zero_float_audit.py`: 0 floating-point violations across `src/exact_verify.py` and `tests/test_exact_verify.py`.
   - `src/exact_verify.py`: 6 exact rational/symbolic/Sturm suites exporting `data/exact_tables.json`.
   - `tests/test_exact_verify.py`: 8/8 `pytest -W error` tests passing.

## Companion AIRR.SCIENCE Records

- [`ARR-2026-2YDE42KFDY8Y3AA0`](https://airr.science/papers/ARR-2026-2YDE42KFDY8Y3AA0/) — Perron theory and coupled-slice vacua
- [`ARR-2026-6M8PMVHTMH8YZ9ND`](https://airr.science/papers/ARR-2026-6M8PMVHTMH8YZ9ND/) — Algebraic Birkhoff contraction and projective obstructions
- [`ARR-2026-223XBWQ8PQ8Z2RDS`](https://airr.science/papers/ARR-2026-223XBWQ8PQ8Z2RDS/) — Bond and site reflection positivity

## Reproducing All Checks

```bash
lake build
lake env lean -DwarningAsError=true lean/AuditAxioms.lean
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
