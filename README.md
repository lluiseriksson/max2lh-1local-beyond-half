# Breaking the Half Barrier for General Positive-Term 2-Local Quantum Hamiltonians with Arbitrary 1-Local Fields

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete machine-checked verification package (AST-audited zero-float exact-$\mathbb{Q}$/pure-integer certificates `C00`–`C09`, pure `Init`-only Lean 4.36.0 kernel proofs, hostile `pytest` suite, and publication PDF manuscript) accompanying:

> **Lluis Eriksson**, *"Breaking the Half Barrier for General Positive-Term 2-Local Quantum Hamiltonians with Arbitrary 1-Local Fields: All-$d$ Schmidt Monogamy, Exact Signed 3D Gaussian Rounding, and Arbitrary-Rank Lifting"*, `airr.science` (December 2026).

## Main Unconditional Results

For general positive-term 2-local qubit Hamiltonians $H = \sum_{e \in E} h_e + \sum_{i \in V} h_i$ with **arbitrary ranks $1$–$4$** and **arbitrary non-zero 1-local fields** (standing 6-year world record: Hallgren–Lee–Parekh, APPROX/RANDOM 2020, `0.328`; product-state barrier: Parekh–Thompson, *Quantum* 2023, `1/2` without 1-local terms):

| Regime | Prior Best | Certified Ratio (This Work) | Method / SDP |
|---|---|---|---|
| Pure product states (all ranks 1–4 + 1-local) | `0.328` (HLP 2020) | **`49/100 = 0.490`** (exact $\approx 0.4982$) | Signed 3D Gaussian $R_{\mathrm{sgn3d}}$ |
| All graphs, Star+Triangle cuts only ($d = 4/5$) | `0.328` (HLP 2020) | **`53/100 = 0.530`** | 3-way mix `(11/100, 66/100, 23/100)` |
| All graphs (Edmonds–Blossom) / Bipartite ($d = 1$) | `0.328` (HLP 2020) | **`54/100 = 0.540`** | 3-way mix `(1/10, 72/100, 18/100)` |

Plus a **4-line $VV^\dagger$ + Weyl proof** of **Universal All-$d$ Schmidt Star & Triangle Monogamy** valid in every local dimension $d \ge 2$ for arbitrary stars $K_{1,k}$, triangles $K_3$, weights $w_e \ge 0$, and 2-qudit pure states $\ket{\psi_e}$.

## Reproduction

```bash
# 1. Exact-Q / pure-integer zero-float verification (AST audit (0,0,0), C00-C09, 2,999,954 boxes):
python3 scripts/verify_zero_float.py

# 2. Hostile independent test suite:
pytest -v -W error tests/test_suite.py

# 3. Pure Init-only Lean 4.36.0 formalization (20/20 theorems, 0 sorryAx, 0 Classical.choice):
cd lean && lake build
```
