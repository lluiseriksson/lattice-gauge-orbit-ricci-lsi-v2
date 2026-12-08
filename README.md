# Ricci Curvature, Sharp Sectional Bounds, Covariant Faddeev-Popov Geometry, and Finite-Dimensional Log-Sobolev Inequalities on the Orbit Space of SU(N_c) Lattice Gauge Theory

**AIRR.SCIENCE Record:** [ARR-2026-7709A2RGAP84Y9YZ](https://airr.science/papers/ARR-2026-7709A2RGAP84Y9YZ/) (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Code License:** MIT | **Manuscript License:** CC-BY-4.0 | **Data License:** CC0-1.0

## Overview

Self-contained v2 upgrade of [ARR-2026-7709A2RGAP84Y9YZ](https://airr.science/papers/ARR-2026-7709A2RGAP84Y9YZ/) establishing:
1. Direct all-$N_c$ matrix-unit Killing trace proof $B_{\mathfrak{su}(N_c)}(X,Y) = 2 N_c \operatorname{tr}(XY)$, Einstein constant $\lambda(N_c,c) = N_c/(2c)$, the four-convention scaling square ($c \in \{2,1,N_c,2N_c\}$), and a 4-line spectral proof of the sharp sectional curvature range $0 \le K_G(X,Y) \le 1/(2c)$.
2. Exact discrete covariant Hodge splitting $T_U\mathcal{A} = \operatorname{im}(d_U) \oplus_\perp \ker(d_U^*)$ and Faddeev-Popov Laplacian $\Delta_U = d_U^* d_U$, exact regular dimension $\dim \mathcal{B}_{\mathrm{reg}} = (b_1(\Gamma)-1)(N_c^2-1)$, and exact maximal reducible codimension $2(b_1(\Gamma)-1)(N_c-1)$.
3. Synthetic $\mathrm{RCD}(N_c/(2c), |E|(N_c^2-1))$ bound on $(\mathcal{B}, d_{\mathcal{B}}, \bar{\nu})$ paired with the volume-independent tensorized and $1$-Lipschitz quotient-pushforward LSI, Poincaré, Talagrand $T_2$, and Herbst concentration package with constant $\alpha_{\mathrm{tens}}(N_c,c) = \frac{N_c^2-1}{N_c^2-2}\frac{N_c}{2c}$ (strictly dominating direct $\mathrm{RCD}(K,N)$ for all $|E| \ge 2$).
4. Exact Weyl-alcove geodesic diameter $\operatorname{diam}(\mathrm{SU}(N_c), g_c) = 2\pi\sqrt{c\lfloor N_c/2\rfloor \lceil N_c/2\rceil / N_c}$, matching Bonnet-Myers at $N_c=2$ and strictly improving it for all $N_c \ge 3$ (asymptotic ratio $1/\sqrt{2}$).
5. Self-contained Rothaus Holley-Stroock proof and exact all-$N_c$ Wilson single-plaquette oscillation ($\omega(N_c)=2$ even, $1+\cos(\pi/N_c)$ odd; exact algebraic SOS certificate $\omega(3)=3/2$ for $\mathrm{SU}(3)$), plus an honest volume-scaling diagnosis.

## Reproducing All Checks

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 build + axiom audit (41 audited theorems)
cd lean
lean -DwarningAsError=true -o LatticeGaugeOrbitRicci.olean LatticeGaugeOrbitRicci.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. AST zero-float audit + exact rational/symbolic SymPy verification + pytest
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```

## Related AIRR.SCIENCE Records
- [ARR-2026-7709A2RGAP84Y9YZ](https://airr.science/papers/ARR-2026-7709A2RGAP84Y9YZ/) — Present record (v2).
- [ARR-2026-4F24313TF996VSTG](https://airr.science/papers/ARR-2026-4F24313TF996VSTG/) — Companion curvature-limits study ($c=1$ convention).
- [ARR-2026-3TG8KQ8WTF9M4SP7](https://airr.science/papers/ARR-2026-3TG8KQ8WTF9M4SP7/) — Companion conditional uniform-LSI program.
