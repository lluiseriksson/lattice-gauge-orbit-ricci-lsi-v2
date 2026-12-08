# Verification Report — ARR-2026-7709A2RGAP84Y9YZ (v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization
- **Files:** `lean/LatticeGaugeOrbitRicci.lean`, `lean/AuditAxioms.lean`
- **Compiler:** Lean 4.36.0 (`leanprover/lean4:v4.36.0`), `-DwarningAsError=true`
- **Dependencies:** Core Lean 4 (`Init` / `Std`) only — ZERO Mathlib, ZERO external packages.
- **Counts:** 39 audited theorems, 0 `sorry`, 0 warnings, 0 `native_decide`.
- **Axioms:** Strictly within `[propext, Classical.choice, Quot.sound]`.

## 2. AST-Audited Zero-Float Exact Python/SymPy Suite
- **AST Auditor:** `src/ast_zero_float_audit.py` — 0 violations across `src/exact_verify.py` and `tests/test_lattice_gauge_orbit_ricci.py` (0 float literals, 0 `float()`/`evalf()`/`round()` calls, 0 floating-point library imports).
- **Exact Suites (`src/exact_verify.py`):**
  1. Full exact symbolic Einstein tensor $\mathrm{Ric}(T_a,T_b) = \frac{N_c}{4}\delta_{ab}$ for $\mathrm{SU}(2)$, $\mathrm{SU}(3)$, $\mathrm{SU}(4)$ and exact basis-plane sectional spectra.
  2. Exact rational Faddeev-Popov operators on the 2-loop bouquet ($\det\Delta_U = 16$) and $2\times 2$ periodic torus (trivial $\dim\ker=3$, abelian $\dim\ker=1$, irreducible $\dim\ker=0$ with $\det\Delta_U = 17048064/25 > 0$).
  3. Exact finite-dimensional Bakry-Émery LSI and Weyl-alcove vs. Bonnet-Myers diameter tables with strict outward rounding.
  4. Exact $\mathrm{SU}(3)$ sum-of-squares Wilson plaquette certificate, odd-$N_c$ oscillation brackets via Machin rational $\pi$, and outward-rounded small-lattice Wilson LSI tables.
  5. Exact symbolic Gross-optimizer Gaussian saturation and discrete $\mathbb{Z}_2$-quotient sum/Dirichlet preservation.
- **Test Suite:** `pytest -W error -v` — 7/7 tests passing.
