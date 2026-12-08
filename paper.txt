AIRR.SCIENCE · ARR-2026-7709A2RGAP84Y9YZ v2 [Mathematical Physics] 2026-12-08

Ricci Curvature, Sharp Sectional Bounds, Covariant
Faddeev–Popov Geometry, and Finite-Dimensional
Log-Sobolev Inequalities on the Orbit Space of SU(Nc)
Lattice Gauge Theory
Lluis Eriksson
Independent Researcher, Östersund, Sweden
editor@airr.science

December 2026 (Version 2; v1 deposited February 2026)
Record: ARR-2026-7709A2RGAP84Y9YZ | Code & Lean 4.36.0:
lluiseriksson/lattice-gauge-orbit-ricci-lsi-v2 (tag v1.0.3)

Abstract
We present a self-contained geometric, analytic, and formally verified treatment of the
orbit space B = A/G of finite-volume SU(Nc ) lattice gauge theory on an arbitrary finite
connected oriented graph Γ = (V, E) (specializing to the periodic torus Λ = (Z/LZ)d ,
d ≥ 2, L ≥ 2), equipped with the one-parameter bi-invariant metric family ⟨X, Y ⟩c =
−c tr(XY ) (c > 0). This v2 revision of ARR-2026-7709A2RGAP84Y9YZ replaces all unproved
general-Nc assertions and floating-point checks of v1 with complete proofs, a standalone
zero-Mathlib Lean 4.36.0 formalization (41 audited theorems, -DwarningAsError=true, 0
sorry, 0 warnings, 0 native_decide, axioms strictly within [propext, Classical.choice,
Quot.sound]), and an AST-audited zero-float exact rational/symbolic Python/SymPy suite
(5 suites, 7/7 pytest -W error). Six substantive results sharpen and extend v1: (1) a direct
all-Nc matrix-unit Killing trace proof yielding Bsu(Nc ) (X, Y ) = 2Nc tr(XY ), Einstein constant
λ(Nc , c) = Nc /(2c), the exact four-convention scaling square (c ∈ {2, 1, Nc , 2Nc }), and a
four-line spectral proof of the sharp all-Nc sectional curvature range 0 ≤ KG (X, Y ) ≤ 1/(2c);
(2) the exact discrete covariant Hodge splitting TU A = im(dU ) ⊕⊥ ker(d∗U ) and Faddeev–Popov
Laplacian ∆U = d∗U dU , proving ker(∆U ) ∼
= Lie(ZG (Holx0 (U ))), global freeness of G/∆(Z(G))
on Airr via spectral projections, the exact principal-stratum dimension dim Breg = (b1 (Γ) −
1)(Nc2 −1) for b1 (Γ) ≥ 2, and the exact maximal reducible-stratum codimension codim(Ared ) =
2(b1 (Γ) − 1)(Nc − 1) ≥ 2(Nc − 1); (3) synthetic curvature-dimension RCD(Nc /(2c), |E|(Nc2 −
1)) on (B, dB , ν̄) paired with a volume-independent tensorized and 1-Lipschitz quotientpushforward Bakry–Émery LSI, Poincaré, Talagrand T2 , and Herbst concentration package
N 2 −1 c
with constant αtens (Nc , c) = Nc2 −2 N
2c , strictly dominating both the direct RCD(K, N ) bound
c

c
αRCD (Nc , c, |E|) = NN−1 N
v1’s Nc /(2c); (4) an exact Weyl-alcove
2c (for all |E| ≥ 2) and p
geodesic diameter theorem diam(SU(Nc ), gc ) = 2π c⌊Nc /2⌋⌈Nc /2⌉/Nc , matching Bonnet–
√
Myers identically at Nc = 2 and strictly improving it for all Nc ≥ 3 (asymptotic ratio 1/ 2);
(5) a self-contained Rothaus proof of Holley–Stroock perturbation coupled with an exact all-Nc
Wilson single-plaquette oscillation theorem (ω(Nc ) = 2 for even Nc , ω(Nc ) = 1 + cos(π/Nc ) for
odd Nc , with an algebraic sum-of-squares certificate proving ω(3) = 3/2 for SU(3)), boosting
certified SU(3) small-lattice Wilson LSI bounds by factors exceeding 1.46× to 62.39× over v1;
and (6) an explicit volume-scaling diagnosis and formalization boundary certifying strictly
finite-volume and single-scale bounds, with no claim of a volume-uniform LSI or continuum
Yang–Mills mass gap.

Contents
1 Introduction

2
1

1.1
1.2
1.3

Motivation and Scope . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
Summary of Main Results in Version 2 . . . . . . . . . . . . . . . . . . . . . . . .
Relation to Companion Works and Epistemic Scope . . . . . . . . . . . . . . . .

2
3
3

2 Bi-Invariant Geometry of SU(Nc ) and the Configuration Space
2.1 Setup and Metric Family . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
2.2 All-Nc Killing Form and Einstein Constant . . . . . . . . . . . . . . . . . . . . .
2.3 Sharp All-Nc Sectional Curvature Range . . . . . . . . . . . . . . . . . . . . . . .

4
4
4
5

3 Covariant Discrete Hodge Decomposition and Orbit-Space Stratification
3.1 Covariant Exterior Derivative and Faddeev–Popov Laplacian . . . . . . . . . . .
3.2 Exact Stratification, Regular Dimension, and Reducible Codimension . . . . . . .

6
6
7

4 Synthetic RCD(K, N ), Finite-Dimensional Bakry–Émery Package, and Exact
Diameter Bounds
9
4.1 Exact Weyl-Alcove Diameter of SU(Nc ) vs. Bonnet–Myers . . . . . . . . . . . . . 10
5 Holley–Stroock Perturbation and Exact All-Nc Wilson Plaquette Oscillation 11
5.1 Self-Contained Holley–Stroock Perturbation Theorem . . . . . . . . . . . . . . . 11
5.2 Exact All-Nc Wilson Plaquette Oscillation . . . . . . . . . . . . . . . . . . . . . . 13
6 Exact Calibration Shadows: Gross Optimizers and Z2 -Quotient Preservation 14
7 Formal Verification, Zero-Float Certification, and Formalization Boundary

15

A Verbatim Index of All 41 Audited Lean 4.36.0 Theorems

16

1

Introduction

1.1

Motivation and Scope

Understanding the Riemannian and metric-measure geometry of gauge orbit spaces is a foundational ingredient in rigorous analyses of lattice gauge theories [23] and multiscale renormalizationgroup (RG) decompositions [3], motivated broadly by the Yang–Mills mass gap problem [17]. In
a finite lattice volume, the configuration space A = G|E| of link variables in a compact semisimple
gauge group G = SU(Nc ) carries a natural bi-invariant product metric invariant under the local
gauge group G = G|V | . Passing to the quotient B = A/G removes redundant gauge degrees of
freedom but introduces metric singularities along the stratum of reducible connections where
stabilizer dimensions jump.
Version 1 of this record (ARR-2026-7709A2RGAP84Y9YZ) observed that applying the
synthetic quotient-stability theorem of Galaz-García, Kell, Mondino, and Sosa [15] to the Einstein
product manifold A bypasses smooth O’Neill submersion computations on the singular stratum
and yields RCD∗ (Nc /4, dim A) and an infinite-dimensional Bakry–Émery log-Sobolev inequality
(LSI) with constant α = (Nc /4)e− osc(Φ) . However, v1 left several mathematical, quantitative, and
verification gaps: (i) the general-Nc Casimir identity facd fbcd = Nc δab was asserted without an
all-Nc proof and only checked numerically in floating point for Nc ∈ {2, 3, 4}; (ii) the sectional
curvature range of SU(Nc ) was estimated by random sampling rather than proved; (iii) the
reducible-stratum codimension and regular quotient dimension were stated heuristically, and the
role of the non-constant orbit-volume Jacobian in preventing naive replacement of N = dim A by
dim Breg was omitted; (iv) the finite dimension N = |E|(Nc2 − 1) was discarded when deriving
the LSI, forfeiting the sharp factor N/(N − 1), Lichnerowicz gap, Talagrand T2 , concentration,
and diameter comparisons; (v) the Wilson plaquette oscillation on SU(Nc ) was not analyzed,

2

missing the exact parity-dependent sharpening ω(3) = 3/2 vs. 2; and (vi) v1 relied on an unlinked
external repository with floating-point NumPy/SciPy scripts and no machine-checked proofs.

1.2

Summary of Main Results in Version 2

This v2 revision is completely self-contained, removes all external code dependencies and floatingpoint verification, and establishes six main theorems:
(1) All-Nc Killing trace, Einstein constant, and sharp sectional range (Theorems 2.1,
2.2, and 2.3): Direct matrix-unit proof that Bsu(Nc ) (X, Y ) = 2Nc tr(XY ) for every Nc ≥ 2,
RicA = N2cc gA,c , the four-convention scaling square (c ∈ {2, 1, Nc , 2Nc }), and a four-line
1
spectral proof that 0 ≤ KG (X, Y ) ≤ 2c
for all Nc ≥ 2 with exact extremal witnesses.
(2) Covariant Hodge splitting, Faddeev–Popov geometry, and exact stratification
(Theorems 3.1 and 3.2): Exact discrete covariant adjunction ⟨dU ξ, X⟩ = ⟨ξ, d∗U X⟩, Faddeev–
Popov Laplacian ∆U = d∗U dU with ker(∆U ) ∼
= Lie(ZG (Holx0 (U ))), exact regular dimension
dim Breg = (b1 (Γ) − 1)(Nc2 − 1) (b1 (Γ) ≥ 2), exact maximal reducible codimension 2(b1 (Γ) −
1)(Nc − 1), and an explanation of the weighted quotient Bakry–Émery curvature cancellation
(H = −∇ log w).
(3) Synthetic RCD(K, N ) and volume-independent tensorized Bakry–Émery package (Theorems 4.1 and 4.3): (B, dB , ν̄) satisfies RCD( N2cc , |E|(Nc2 − 1)), while single-factor
Bakry–Émery, product tensorization, and 1-Lipschitz quotient pushforward yield the strictly
sharper volume-independent LSI, Poincaré, Talagrand T2 , and Herbst concentration constant
2
c −1 Nc
αtens (Nc , c) = N
≥ αRCD (Nc , c, |E|) > N2cc (strictly stronger for all |E| ≥ 2).
Nc2 −2 2c
(4) Exact Weyl-alcove diameter
vs. Bonnet–Myers (Theorem 4.4): Exact geodesic diameter
p
diam(SU(Nc ), gc ) = 2π c⌊Nc /2⌋⌈Nc /2⌉/Nc for every Nc ≥ 2, matching Bonnet–Myers
√
identically at Nc = 2 and strictly improving it for all Nc ≥ 3 with asymptotic ratio 1/ 2.
(5) Self-contained Holley–Stroock and exact all-Nc Wilson plaquette oscillation (Theorems 5.1 and 5.2): Complete Rothaus variational proof of Holley–Stroock perturbation paired
with the exact oscillation formula ω(Nc ) = 2 (even Nc ) and ω(Nc ) = 1 + cos(π/Nc ) (odd
Nc ≥ 3), anchored for SU(3) by the exact algebraic sum-of-squares identity Re tr(U ) + 32 =
1
2
2
2 [(1 + cos θ1 + cos θ2 ) + (sin θ1 − sin θ2 ) ] ≥ 0, which yields ω(3) = 3/2.
(6) Machine-checked Lean 4.36.0 and zero-float SymPy certification (Section 7): 41
standalone zero-Mathlib Lean 4.36.0 theorems and 5 AST-audited zero-float exact rational/symbolic Python/SymPy suites (7/7 pytest -W error), with an explicit formalization
boundary (Table 3) separating machine-checked steps from imported metric-measure theorems.

1.3

Relation to Companion Works and Epistemic Scope

The present paper provides the finite-volume geometric input for single-scale conditional LSIs. In
the AIRR.SCIENCE record family, a companion note [10] analyzes structural limits of curvature
methods and uses the c = 1 (− tr) metric convention (λ = Nc /2), which aligns identically with
our convention square (Theorem 2.2). A separate conditional program [14] (and its windowed
assembly companions [9, 13, 12, 11]) investigates analytic cross-scale oscillation controls; none of
those companion hypotheses are assumed or proved here. As proved explicitly in Corollary 5.3,
global Holley–Stroock decays exponentially with lattice volume |P|, so this paper establishes
strictly finite-volume and single-scale fiber-conditioned inequalities, not a volume-uniform LSI or
continuum Yang–Mills mass gap.

3

2

Bi-Invariant Geometry of SU(Nc ) and the Configuration Space

2.1

Setup and Metric Family

Let Γ = (V, E) be a finite connected oriented graph with |V | ≥ 1 vertices, |E| ≥ 1 oriented edges
e = (e− , e+ ) (allowing self-loops and parallel edges), and first Betti number b1 (Γ) = |E|−|V |+1 ≥
0. The primary lattice specialization is the d-dimensional periodic torus Λ = (Z/LZ)d with d ≥ 2
and L ≥ 2, which has |V | = Ld , |E| = dLd , and b1 (Λ) = (d − 1)Ld + 1 ≥ 5.
Let G = SU(Nc ) (Nc ≥ 2), with Lie algebra g = su(Nc ) = {X ∈ gl(Nc , C) : X ∗ = −X, tr X =
0} of real dimension dim G = Nc2 − 1. The configuration space A, local gauge group G, gauge
action, and orbit space B are
A=

Y

G=

G,

e∈E

Y

G,

(g · U )e = ge+ Ue ge−1
−,

B = A/G.

(1)

x∈V

For any scaling constant c > 0, we equip g with the Ad-invariant positive-definite inner product
⟨X, Y ⟩c := −c tr(XY ) = c tr(X ∗ Y ),

X, Y ∈ su(Nc ),

(2)

extending by left (equivalently right) translation to a bi-invariant Riemannian metric gc on G,
and by orthogonal direct sum to the product metric gA,c on A:
⟨X, Y ⟩A,c =

X

⟨Xe , Ye ⟩c = −c

e∈E

X

X, Y ∈ TU A ∼
=

tr(Xe Ye ),

e∈E

M

(3)

g,

e∈E

∼

using right trivialization g −
→ TUe G via Xe 7→ Xe Ue . Because gc is bi-invariant, every element
g ∈ G acts on (A, gA,c , VolA ) by a volume-preserving isometry.

2.2

All-Nc Killing Form and Einstein Constant

Theorem 2.1 (All-Nc Matrix-Unit Killing Trace Identity). For every integer Nc ≥ 2 and all
matrices X, Y ∈ gl(Nc , C), the Killing form Bgl(Nc ) (X, Y ) := tr(adX ◦ adY ) satisfies
Bgl(Nc ) (X, Y ) = 2Nc tr(XY ) − 2 tr(X) tr(Y ).

(4)

Restricting to su(Nc ) yields, identically for every Nc ≥ 2 and c > 0,
Bsu(Nc ) (X, Y ) = 2Nc tr(XY ) = −

2Nc
⟨X, Y ⟩c .
c

N 2 −1

c
In any gc -orthonormal basis {Ta }a=1
of su(Nc ) with real structure constants [Ta , Tb ] =
the structure constants are totally antisymmetric and satisfy

Nc2 −1

X

fac′ d fbc′ d =

c′ ,d=1

(5)
P

d fabd Td ,

2Nc
δab .
c

(6)

Proof. Consider the standard matrix-unit basis {Eij }1≤i,j≤Nc of gl(Nc , C). Direct expansion gives
adX (adY (Eij )) = X(Y Eij − Eij Y ) − (Y Eij − Eij Y )X = (XY )Eij − XEij Y − Y Eij X + Eij (Y X).
Extracting the (i, j)-matrix entry (the diagonal coefficient of Eij in adX ◦ adY (Eij )) yields


adX (adY (Eij )) ij = (XY )ii − Xii Yjj − Yii Xjj + (Y X)jj .


Summing over all 1 ≤ i, j ≤ Nc and using trace cyclicity tr(Y X) = tr(XY ) gives
Bgl(Nc ) (X, Y ) = Nc tr(XY ) − (tr X)(tr Y ) − (tr Y )(tr X) + Nc tr(Y X)
= 2Nc tr(XY ) − 2 tr(X) tr(Y ),
4

establishing (4) (machine-checked over Z for arbitrary n ∈ N in Lean 4, Theorems matTr_mul_comm
and killingGL_exact).
Now let X, Y ∈ su(Nc ). Since gl(Nc , C) = su(Nc ) ⊗R C ⊕ CINc and adX (INc ) = 0, the real
trace of adX ◦ adY on su(Nc ) equals the complex trace of its C-linear extension on gl(Nc , C).
Since tr X = tr Y = 0, (4) reduces to Bsu(Nc ) (X, Y ) = 2Nc tr(XY ) = − 2Nc c ⟨X, Y ⟩c (Lean 4:
killingSU_exact).
Finally, Ad-invariance of ⟨·, ·⟩c implies ⟨[Ta , Tb ], Td ⟩c = −⟨Tb , [Ta , Td ]⟩c , so fabd is totally
antisymmetric. Expanding tr(adTa ◦ adTb ) in {Td } gives
Bsu(Nc ) (Ta , Tb ) =

X

fbc′ d fadc′ = −

c′ ,d

X

fac′ d fbc′ d ,

c′ ,d

and comparing with Bsu(Nc ) (Ta , Tb ) = − 2Nc c δab proves (6).
Theorem 2.2 (Einstein Property and Metric-Convention Square). For every Nc ≥ 2 and c > 0,
(G, gc ) and the product configuration space (A, gA,c ) are Einstein manifolds with identical Einstein
constant
Nc
.
(7)
RicG = λ(Nc , c) gc ,
RicA = λ(Nc , c) gA,c ,
λ(Nc , c) :=
2c
Under metric rescaling gκc = κgc (κ > 0), the (0, 2) Ricci tensor is invariant and the Einstein
constant scales as λ(Nc , κc) = κ−1 λ(Nc , c). In particular, the four standard normalizations satisfy:
Normalization

c

Metric ⟨X, Y ⟩c

Einstein λ(Nc , c)

SU(2) / SU(3) / SU(4)

Standard v1/v2
Companion [10]
Color-scaled
Canonical Killing

2
1
Nc
2Nc

−2 tr(XY )
− tr(XY )
−Nc tr(XY )
−Bsu(Nc ) (X, Y )

Nc /4
Nc /2
1/2
1/4

1/2 / 3/4 / 1
1 / 3/2 / 2
1/2 / 1/2 / 1/2
1/4 / 1/4 / 1/4

Proof. By Milnor’s curvature formula for bi-invariant metrics on compact Lie groups [19,
Lemma 7.2 and Corollary 7.6], the Riemannian sectional and Ricci curvatures of (G, gc ) are
1
KG (X, Y ) = ∥[X, Y ]∥2c
4

1
RicG (X, Y ) = − Bsu(Nc ) (X, Y ).
4
(8)
Substituting (5) immediately yields RicG (X, Y ) = N2cc ⟨X, Y ⟩c . Because (A, gA,c ) is the Riemannian product of |E| copies of (G, gc ), mixed Ricci components vanish and RicA (X, Y ) =
P
Nc
−1
e∈E RicG (Xe , Ye ) = 2c ⟨X, Y ⟩A,c . The scaling law λ(Nc , κc) = κ λ(Nc , c) and the four table
entries are immediate (Lean 4: einsteinConst_scaling and convention_c2/c1/cNc/killing).

2.3

(X ⊥ Y, ∥X∥c = ∥Y ∥c = 1),

Sharp All-Nc Sectional Curvature Range

Theorem 2.3 (Exact Sharp Sectional Curvature Range of SU(Nc )). For every integer Nc ≥ 2,
every c > 0, and every gc -orthonormal 2-plane span(X, Y ) ⊂ su(Nc ),
1
1
0 ≤ KG (X, Y ) = ∥[X, Y ]∥2c ≤ .
4
2c

(9)

Both endpoints are attained exactly:
√
1
(i) For Nc = 2, KG ≡ 2c
is constant (G is the round 3-sphere S 3 of radius 2c).
(ii) For every Nc ≥ 3, min KG = 0 is attained on every Cartan 2-plane (e.g. span(T3 , T8 )
1
in su(3)), and max KG = 2c
is attained on every embedded root su(2) 2-plane (e.g.
span(T1 , T2 )).

5

Proof. Since ∥Z∥2c = c∥Z∥2F where ∥Z∥2F = tr(Z ∗ Z) is the Frobenius norm, the upper bound
1
KG (X, Y ) ≤ 2c
is equivalent to the skew-Hermitian specialization of the Böttcher–Wenzel
inequality [5]:
∥[X, Y ]∥2F ≤ 2∥X∥2F ∥Y ∥2F
∀X, Y ∈ su(Nc ).
(10)
We give a self-contained four-line proof of (10). Since X ∈ su(Nc ) is skew-Hermitian, there exists
U ∈ U(Nc ) such that U ∗ XU = i diag(λ1 , . . . , λNc ) with λj ∈ R. Setting Ỹ = U ∗ Y U , unitary
P c 2
P
2
∗
2
invariance of ∥ · ∥F gives ∥X∥2F = N
j,k |Ỹjk | , and [U XU, Ỹ ]jk = i(λj − λk )Ỹjk .
r=1 λr , ∥Y ∥F =
Hence
∥[X, Y ]∥2F =

Nc
X

(λj − λk )2 |Ỹjk |2 .

j,k=1

For j = k the factor (λj − λk )2 vanishes; for j ̸= k,
(λj − λk )2 ≤ 2(λ2j + λ2k ) ≤ 2

Nc
X

λ2r = 2∥X∥2F .

r=1

Multiplying by |Ỹjk |2 ≥ 0 and summing over j, k yields ∥[X, Y ]∥2F ≤ 2∥X∥2F ∥Y ∥2F (machinechecked for arbitrary n ∈ N in Lean 4, Theorems spectral_commutator_bound and
spectral_commutator_nonneg). Rescaling to ∥ · ∥c gives
1
1
1
c
KG (X, Y ) = c∥[X, Y ]∥2F ≤ ∥X∥2F ∥Y ∥2F = ∥X∥2c ∥Y ∥2c = .
4
2
2c
2c
For tightness, embed the orthonormal Pauli generators Ta = − √i2c σa (a = 1, 2, 3) into the top-left

1
2×2 block of su(Nc ). They satisfy ∥Ta ∥c = 1 and [T1 , T2 ] = 2/c T3 , so KG (T1 , T2 ) = 14 (2/c) = 2c
(Lean 4: spectral_commutator_root_tight). For Nc = 2, any orthonormal pair in su(2) spans
the orthogonal complement of a unit vector Z, so ∥[X, Y ]∥2c = 2c identically. For Nc ≥ 3, the
Cartan subalgebra has dimension Nc − 1 ≥ 2, and any two orthonormal commuting diagonal
generators satisfy KG (X, Y ) = 0.

p

Remark 2.4 (Exact Symbolic Tensor Audit for SU(2), SU(3), and SU(4)). In the c = 2 convention, the basis Ta = − 2i σa for SU(2) satisfies [Ta , Tb ] = +εabc Tc with f123 = +1 (fixing
the sign slip of early drafts, verified in Lean 4: su2_eps_antisymm, su2_casimir_exact),
and
√
i
1
the Gell-Mann basis Ta = − 2 λa for SU(3) has exact structure constants in 2 Z[ 3] satisfying
P
c,d facd fbcd = 3δab (Lean 4: su3_casimir_rational_part, su3_casimir_irrational_part,
su3_cartan_flat_and_root_max). Our zero-float SymPy suite (Section 7) verifies the complete
Einstein tensor Ric(Ta , Tb ) = N4c δab for all pairs (a, b) in SU(2) (3 × 3), SU(3) (8 × 8), and SU(4)
(15 × 15, 174 nonzero fabc entries), and certifies the exact basis-plane sectional spectra: {1/4} for
SU(2), {0, 1/16, 3/16, 1/4} for SU(3), and {0, 1/48, 1/16, 1/12, 1/6, 3/16, 1/4} for SU(4).

3

Covariant Discrete Hodge Decomposition and Orbit-Space
Stratification

3.1

Covariant Exterior Derivative and Faddeev–Popov Laplacian

tξ
Fix a connection U ∈ A. Differentiating the gauge action (g · U )e = ge+ Ue ge−1
− at g = e
(ξ ∈ Lie(G) = g|V | ) in right trivialization defines the gauge-covariant discrete exterior derivative
dU : g|V | → g|E| :
(dU ξ)e := ξe+ − AdUe (ξe− ),
e = (e− , e+ ) ∈ E.
(11)

The vertical subspace is VU := im(dU ) ⊂ TU A, and the horizontal subspace is its gA,c -orthogonal
complement HU := VU⊥ .

6

Theorem 3.1 (Covariant Hodge Splitting and Faddeev–Popov Laplacian). Equip g|V | and g|E|
with the direct-sum inner products ⟨·, ·⟩V,c and ⟨·, ·⟩E,c .
(i) (Exact adjunction and horizontal characterization) The formal adjoint d∗U : g|E| → g|V |
satisfying ⟨dU ξ, X⟩E,c = ⟨ξ, d∗U X⟩V,c is the covariant discrete divergence
(d∗U X)x =

X

X

Xe −

e: e− =x

e: e+ =x

AdUe−1 (Xe ),

x ∈ V.

(12)

Hence TU A = im(dU ) ⊕⊥ ker(d∗U ), i.e. X ∈ HU ⇐⇒ d∗U X = 0.
(ii) (Faddeev–Popov Laplacian) The operator ∆U := d∗U dU : g|V | → g|V | acts explicitly by
(∆U ξ)x = degΓ (x) ξx −

AdUe (ξe− ) −

X
e: e+ =x

X
e: e− =x

AdUe−1 (ξe+ ),

(13)

where degΓ (x) = |{e : e+ = x}| + |{e : e− = x}|. It is symmetric and positive semi-definite:
⟨ξ, ∆U ξ⟩V,c = ∥dU ξ∥2E,c ≥ 0.
(iii) (Kernel–holonomy correspondence) For any base vertex x0 ∈ V ,


ker(∆U ) = ker(dU ) ∼
= ζ ∈ g : AdWγ (ζ) = ζ ∀γ ∈ π1 (Γ, x0 ) = Lie ZG (Holx0 (U )) , (14)

where Wγ ∈ G denotes the ordered path-product holonomy along a loop γ based at x0 .
Proof. For (i), since AdUe is orthogonal for ⟨·, ·⟩c with adjoint AdUe−1 ,
⟨dU ξ, X⟩E,c =

X

⟨ξe+ , Xe ⟩c − ⟨ξe− , AdUe−1 Xe ⟩c



e∈E

=

XD
x∈V

ξx ,

X

Xe −

X
e− =x

e+ =x

AdUe−1 Xe

E
c

= ⟨ξ, d∗U X⟩V,c .

Thus HU = (im dU )⊥ = ker(d∗U ). For (ii), substituting (11) into (12) and using AdUe−1 ◦ AdUe = idg
gives (13); symmetry and ⟨ξ, ∆U ξ⟩ = ∥dU ξ∥2 ≥ 0 follow immediately from (i). For (iii), ∆U ξ =
0 =⇒ ∥dU ξ∥2 = 0 =⇒ dU ξ = 0, and conversely dU ξ = 0 =⇒ ∆U ξ = 0 (parts (i)–(iii) up to
ker ∆U = ker dU are machine-checked in Lean 4: covDiff_adj_covDiv, hodge_orthogonality,
faddeevPopov_symm, faddeevPopov_quad_nonneg, and faddeevPopov_ker_iff). Finally,
dU ξ = 0 means ξe+ = AdUe (ξe− ) for every edge e ∈ E. Because Γ is connected, ξx is uniquely
determined by ζ := ξx0 via parallel transport along a spanning tree T ⊂ E, and consistency across
every cotree edge e ∈ E \ T is equivalent to AdWγe (ζ) = ζ for the fundamental loop γe , proving
(14).

3.2

Exact Stratification, Regular Dimension, and Reducible Codimension

Fix a spanning tree T ⊂ E of the connected graph Γ = (V, E) (|T | = |V | − 1) and a base vertex
x0 ∈ V . Applying the unique gauge transformation g ∈ G with gx0 = I that sets Ue = I for all
e ∈ T (maximal-tree / axial gauge) gives a canonical homeomorphism (and pushforward Haar
measure isomorphism)
B = A/G ∼
=top, meas Gb1 (Γ) / AdG ,

b1 (Γ) = |E| − |V | + 1,

(15)

where G acts diagonally by simultaneous conjugation on the b1 (Γ) cotree holonomies (W1 , . . . , Wb1 ).
(Note that (15) is not a Riemannian isometry unless T = ∅, because horizontal vectors in
HU = ker(d∗U ) carry non-zero components along tree edges.)
Theorem 3.2 (Exact Orbit-Space Stratification and Reducible-Stratum Codimension). Let
Γ = (V, E) be finite and connected with b1 = b1 (Γ) = |E| − |V | + 1, and let G = SU(Nc ) (Nc ≥ 2).
Denote by Breg ⊂ B the principal (minimal-stabilizer) orbit stratum.
(i) If b1 = 0 (Γ is a tree), B = Breg is a single point (dim B = 0).
7

(ii) If b1 = 1 (Γ is a single loop), no connection has discrete stabilizer: the principal stabilizer
is a maximal torus TG ∼
= U(1)Nc −1 , and the principal orbit stratum Breg ∼
= TG,reg /W has
dimension Nc − 1.
(iii) If b1 ≥ 2 (in particular, for every periodic torus Λ = (Z/LZ)d with d ≥ 2, L ≥ 2, where
b1 (Λ) = (d − 1)Ld + 1 ≥ 5), the irreducible locus Airr := {U ∈ A : ker(∆U ) = {0}} is
open, dense, and of full Haar measure. On Airr , the full centralizer ZG (Holx0 (U )) equals
the discrete center Z(G) ∼
= Z/Nc Z; hence the effective gauge group Geff = G/∆(Z(G)) acts
globally freely on Airr , and the principal stratum Breg = Airr /G is a smooth manifold of
exact dimension
dim Breg = (b1 − 1)(Nc2 − 1) = (|E| − |V |)(Nc2 − 1) = dim A − dim G.

(16)

Moreover, the reducible locus Ared = A \ Airr is a closed real-algebraic stratified subset—
a finite union of locally closed orbit-type submanifolds (singular where deeper stabilizer
strata meet, e.g. the quadratic cone {X1 × X2 = 0} near (I, I) for Nc = 2, b1 = 2)—
whose top-dimensional smooth strata correspond to Levi subgroups conjugate to Hmax =
S(U(1) × U(Nc − 1)) and have exact codimension
codim(Ared ) = 2(b1 − 1)(Nc − 1) ≥ 2(Nc − 1) ≥ 2.

(17)

Proof. Parts (i) and (ii) follow directly from (15): G0 / AdG = {pt} and G1 / AdG ∼
= TG /W . For
(iii), let b1 ≥ 2. First, we prove global freeness of Geff on Airr : suppose g ∈ ZSU(Nc ) (Holx0 (U )) \
Z(SU(Nc )). Because g is unitary and not a scalar multiple of INc , its spectral decomposition
P
g = rj=1 eiαj Pj has r ≥ 2 distinct eigenvalues with mutually orthogonal non-zero spectral
P
projections Pj ( rj=1 Pj = INc ). Every W ∈ Holx0 (U ) commutes with g, hence with every
polynomial in g, and thus with each Pj . Choosing real weights c1 , . . . , cr not all equal with
Pr
j rank(Pj ) = 0 (possible since r ≥ 2), the non-zero traceless skew-Hermitian matrix
j=1 cP
ζ := i rj=1 cj Pj ∈ su(Nc ) \ {0} commutes with all of Holx0 (U ), contradicting ker(∆U ) = {0} by
Theorem 3.1(iii). Thus StabG (U ) = ∆(Z(G)) for every U ∈ Airr , so Geff acts freely and properly
on Airr , making Breg = Airr /G a smooth manifold of dimension (16).
Next, U ∈ Ared if and only if the cotree holonomies (W1 , . . . , Wb1 ) ∈ Gb1 commute with a
non-zero ζ ∈ su(Nc ), equivalently lie in a proper centralizer ZG (exp(Rζ)). Every such centralizer
is conjugate to a block-diagonal Levi subgroup H(m1 ,...,mr ) = S(U(m1 ) × · · · × U(mr )) with r ≥ 2
P
P 2
and
mj = Nc . Its dimension
mj − 1 is strictly maximized over partitions with r ≥ 2 by
(1, Nc − 1), giving
dim Hmax = 1 + (Nc − 1)2 − 1 = dim G − 2(Nc − 1),

dim(G/Hmax ) = 2(Nc − 1).

In the tree-fixed slice Gb1 (dimension b1 dim G), the compact orbit-type stratification partitions
Ared into finitely many locally closed orbit-type submanifolds. The image of the conjugation map
b1 → Gb1 is a closed real-algebraic set of dimension at most
(G/Hmax ) × Hmax
dim(G/Hmax ) + b1 dim Hmax = 2(Nc − 1) + b1 dim G − 2(Nc − 1) = b1 dim G − 2(b1 − 1)(Nc − 1).


Because the normalizer of Hmax in G has finite index over Hmax , this map is finite-to-one on
the open dense subset of tuples generating Hmax (where the image is a smooth locally closed
submanifold), so the top-stratum dimension is exact. Pulling back along the spanning-tree gauge
slice preserves codimension, yielding (17). Since codim(Ared ) ≥ 2 > 0, Airr is open, dense, and
of full Haar measure (dimension, codimension, and torus Betti bounds are machine-checked in
Lean 4: dimBReg_eq_dimA_sub_dimG, codimRed_ge_two, and torus_betti_ge_five).
Example 3.3 (Exact Zero-Float Rational Faddeev–Popov Witnesses). Using the exact
Cayley/Euler–Rodrigues map q = (w, x, y, z) ∈ Z4 \ {0} 7→ Adq ∈ SO(3, Q) for G = SU(2):

8

• Two-loop bouquet (|V | = 1, |E| = 2, b1 = 2, dim A = 6, dim Breg = 3): choosing q1 =
(1, 1, 0, 0) (Rx (π/2)) and q2 = (1, 0, 0, 1) (Rz (π/2)) in SO(3, Z) gives ∆U = diag(2, 4, 2), so
⟨ξ, ∆U ξ⟩ ≥ 2∥ξ∥2 , ker(∆U ) = {0}, and det(∆U ) = 16 (machine-checked in Lean 4: bouquetS
U2Irr_faddeevPopov_pos).
• 2 × 2 periodic torus (|V | = 4, |E| = 8, b1 = 5, dim A = 24, dim Breg = 12; vertices
0=(0, 0), 1=(1, 0), 2=(0, 1), 3=(1, 1); oriented edges (0, 1), (1, 0), (2, 3), (3, 2), (0, 2), (2, 0),
(1, 3), (3, 1)): our zero-float SymPy suite verifies exactly (i) trivial connection (qe = (1, 0, 0, 0))
=⇒ dim ker(∆I ) = 3 (det = 0); (ii) abelian z-axis connection with link transports I3 ,
Ad(2,0,0,1) , I3 , Ad(3,0,0,1) , I3 , Ad(2,0,0,1) , I3 , Ad(3,0,0,1) =⇒ dim ker(∆Uab ) = 1 (det = 0);
and (iii) irreducible rational connection with link transports I3 , Ad(1,1,0,0) , I3 , Ad(2,0,1,0) , I3 ,
Ad(1,1,1,1) , I3 , Ad(1,1,0,0) =⇒ dim ker(∆Uirr ) = 0, dim HU = dim ker(d∗U ) = 12, and exact
determinant det(∆Uirr ) = 17,048,064/25 > 0.
Remark 3.4 (Weighted Quotient Geometry and Persistence of N = dim A). On Breg , the quotient
map π : Airr → Breg is a Riemannian submersion whose pushforward volume measure ν =
π# VolA is a weighted
measure dν = w([U ]) d VolBreg , where the orbit-volume Jacobian w([U ]) =
p
Vol(G · U ) ∝ det(∆U ) varies across Breg and vanishes on the singular stratum det(∆U ) = 0.
Consequently, the fibers G · U are not totally geodesic (their mean-curvature vector is H =
−∇ log w =
̸ 0). By O’Neill’s Ricci submersion formula [20] (cf. Besse [4, Proposition 9.36(c)]),
the unweighted horizontal Ricci tensor RicB (X, X) receives +3∥AX ∥2 from horizontal O’Neill
curvature, −∥AX ∥2 from mixed vertical–horizontal curvature (net +2∥AX ∥2 , as illustrated by the
Hopf fibration S 3 (1) → S 2 (1/2) where RicB = 4, RicA = 2, ∥AX ∥2 = 1, and w is constant), and
a mean-curvature derivative term that cancels identically against − Hess(log w) in the weighted
Bakry–Émery Ricci tensor RicB,ν (X, X) = RicB (X, X) − Hess(log w)(X, X) ≥ RicA (X̃, X̃) +
2∥AX̃ ∥2 . Precisely because w is non-constant, the finite-dimensional N -Bakry–Émery tensor
1
requires the penalization term − N −dim
Breg d log w ⊗ d log w, which is why quotient stability
guarantees synthetic dimension N = dim A rather than dim Breg .

4

Synthetic RCD(K, N ), Finite-Dimensional Bakry–Émery Package, and Exact Diameter Bounds

Equip B = A/G with the quotient distance dB ([U ], [V ]) := inf g∈G dA (U, g · V ) and the normalized
pushforward Haar probability measure ν̄ := ν/ν(B) = π# (VolA / Vol(A)).
Theorem 4.1 (Synthetic Curvature-Dimension of the Orbit Space). For every finite connected
graph Γ = (V, E) with |E| ≥ 1, every Nc ≥ 2, and every c > 0, the compact metric-measure space
(B, dB , ν̄) satisfies the Riemannian curvature-dimension condition RCD∗ (K, N )—equivalently
RCD(K, N )—with
Nc
K=
> 0,
N = dim A = |E|(Nc2 − 1) ≥ 3.
(18)
2c
Proof. By Theorem 2.2, (A, dA , VolA / Vol(A)) is a smooth compact Riemannian manifold of
dimension N = |E|(Nc2 − 1) with RicA = KgA,c , hence satisfies RCD∗ (K, N ) [18, 22, 1, 8]. The
compact Lie group G = SU(Nc )|V | acts on A by measure-preserving isometries (bi-invariance
of gc ). Applying the quotient-stability theorem of Galaz-García, Kell, Mondino, and Sosa
[15, Theorem 1.1], the quotient (B, dB , ν̄) satisfies RCD∗ (K, N ). Because RCD∗ (K, N ) spaces
are essentially non-branching and K > 0, the Cavalletti–Milman globalization theorem [6,
Corollary 13.7] yields full equivalence RCD∗ (K, N ) ⇐⇒ RCD(K, N ).
Definition 4.2 (Log-Sobolev Convention). A probability measure µ on a metric-measure space
(X, d, µ) satisfies LSI(α) (α > 0) if for every Lipschitz function f : X → R,
Entµ (f 2 ) :=

Z
X

f 2 log f 2 dµ −

Z
X



f 2 dµ log
9

Z
X



f 2 dµ ≤

2
α

Z
X

|∇f |2 dµ,

(19)

where |∇f |(x) := lim supy→x |f (y) − Rf (x)|/d(y, x) is the local Lipschitz slope. (Under the
alternative convention Entµ (f 2 ) ≤ ρ−1 |∇f |2 dµ, ρ = α/2.)
Theorem 4.3 (Volume-Independent Tensorized Bakry–Émery Package on B). Under the hypotheses of Theorem 4.1, define the volume-independent tensorized Bakry–Émery constant αtens (Nc , c)
and the direct synthetic RCD(K, N ) constant αRCD (Nc , c, |E|) by
αtens (Nc , c) :=

Nc2 − 1 Nc
·
,
Nc2 − 2 2c

αRCD (Nc , c, |E|) :=

|E|(Nc2 − 1)
Nc
·
.
2
|E|(Nc − 1) − 1 2c

(20)

Then αtens (Nc , c) ≥ αRCD (Nc , c, |E|) > N2cc , with strict inequality αtens > αRCD for all |E| ≥ 2
(and equality iff |E| = 1). Moreover, (B, dB , ν̄) simultaneously satisfies all four inequalities below
with the volume-independent constant αtens (Nc , c):
(i) (Volume-independent finite-dimensional LSI) ν̄ satisfies LSI(αtens (Nc , c)), strictly improving
2
c −1
v1’s αv1 = Nc /4 (at c = 2) by the volume-independent factor N
(e.g. 3/2× for SU(2),
Nc2 −2
8/7× for SU(3), 15/14× for SU(4)).
R
(ii) (Spectral gap / Poincaré) For every Lipschitz f on B, Varν̄ (f ) ≤ αtens (Nc , c)−1 B |∇f |2 dν̄.
(iii) (Talagrand T2 transport-entropy) For every probability measure ρν̄ ≪ ν̄, W22 (ρν̄, ν̄) ≤
2
αtens (Nc ,c) Entν̄ (ρ).
(iv) (Herbst sub-Gaussian concentration) For every 1-Lipschitz gauge-invariant observable
F : B → R and every t > 0,
αtens (Nc , c) t2
ν̄ F − Eν̄ [F ] ≥ t ≤ exp −
2

!



(21)

.

Proof. First, on a single compact Einstein factor (G, gc , HaarG ) of dimension dG = Nc2 − 1 ≥ 3
with RicG = N2cc gc (Theorem 2.2), the finite-dimensional Bakry–Émery theorem [2, Theorem 5.7.4]
establishes LSI(αtens (Nc , c)) with αtens (Nc , c) = dGdG−1 N2cc . Second, by exact product tensorization
of the log-Sobolev inequality [2, Proposition 5.2.7], the product Haar probability measure HaarA =
⊗|E|
HaarG on A = G|E| satisfies LSI(αtens (Nc , c)) with the unchanged volume-independent constant.
Third, because G acts by isometries, the quotient projection π : (A, dA ) → (B, dB ) is 1-Lipschitz,
so every Lipschitz function f : B → R pulls back to a Lipschitz function f ◦ π on A with
|∇(f ◦ π)|(U ) ≤ |∇f |(π(U )) pointwise. Since ν̄ = π# (HaarA ),
Entν̄ (f ) = EntHaarA ((f ◦ π) ) ≤
2

2

2
αtens

Z
A

2

|∇(f ◦ π)| dHaarA ≤

2

Z

αtens

B

|∇f |2 dν̄,

proving (i). (By contrast, applying Cavalletti–Mondino [7, Theorem 1.6] directly to Theorem 4.1
yields the weaker |E|-dependent constant αRCD (Nc , c, |E|), whereas Theorem 4.1 remains essential
for the synthetic Ricci, Brunn–Minkowski, and metric-measure Bochner structure on B.) Linearizing (i) around f = 1 + εh yields the Poincaré inequality (ii). Because (B, dB , ν̄) is an RCD(K, N )
space (Theorem 4.1), the Hopf–Lax descending-slope identity |∇− Qt f | = |∇Qt f | holds ν̄-a.e., so
the Otto–Villani / Gigli–Ledoux theorem [21, 16] yields (iii) from (i). Finally, the Herbst argument [2, Proposition 5.4.1] yields (iv) from (i). The strict ordering αtens ≥ αRCD (|E|) > Nc /(2c)
(strictly > for |E| ≥ 2) and antitonicity of αRCD in |E| are machine-checked over exact rationals
in Lean 4 (alphaZero_gt_einstein, alphaZero_antitone_edges, alphaTens_ge_alphaZero,
and alphaTens_gt_alphaZero_of_edges_ge_two).

4.1

Exact Weyl-Alcove Diameter of SU(Nc ) vs. Bonnet–Myers

Theorem 4.4 (Exact Geodesic Diameter of SU(Nc ) and Quotient Diameter Comparison). For
every Nc ≥ 2 and c > 0, the exact Riemannian diameter of (SU(Nc ), gc ) is
s

diam(SU(Nc ), gc ) = 2π c
10

⌊Nc /2⌋⌈Nc /2⌉
,
Nc

(22)

−2πi⌊Nc /2⌋/Nc I
attained at the central element
Nc ∈ Z(SU(Nc )). Comparing the direct quop e
tient bound diam(B, dB ) p
≤
|E| diam(SU(Nc ), gc ) with the synthetic Bonnet–Myers bound
diamBM (SU(Nc ), gc ) := π 2c(Nc2 − 2)/Nc from RCD(Nc /(2c), Nc2 − 1) gives

2⌊Nc /2⌋⌈Nc /2⌉
diam(SU(Nc ), gc )2
=
≤ 1,
2
diamBM (SU(Nc ), gc )
Nc2 − 2

(23)

with exact equality if and only if Nc = 2 (diam = 2π√ c/2), strict inequality for all Nc ≥ 3, and
limit 1/2 as Nc → ∞ (asymptotic diameter ratio 1/ 2).
p

Proof. By bi-invariance of gc , diam(SU(Nc ), gc ) = maxU ∈SU(Nc ) dc (I, U ), and since every U ∈
P c
SU(Nc ) is unitarily conjugate to exp(i diag(ϕ1 , . . . , ϕNc )) with ϕ ∈ RNc , N
j=1 ϕj = 0, the geodesic
distance from I is
dc (I, U )2 = c min

Nc
nX

ϕ2j :

j=1

Nc
X

o

ϕj = 0, eiϕj = eigenvalues of U .

j=1

For any minimizing lift ϕ, we must have maxj ϕj −minj ϕj ≤ 2π: indeed, if ϕa −ϕb > 2π, replacing
P
P
(ϕa , ϕb ) by (ϕa − 2π, ϕb + 2π) preserves ϕj = 0 and the exponentials eiϕj , while reducing ϕ2j
by 4π(ϕa − ϕb − 2π) > 0. Thus every minimizing lift lies in the compact convex polytope
n

PNc := ϕ ∈ RNc :

Nc
X

o

ϕj = 0, max ϕj − min ϕj ≤ 2π .
j

j=1

j

2
c
Because f (ϕ) = N
j=1 ϕj is strictly convex on PNc , its maximum on PNc is attained at an extreme
point of PNc . Let ϕ ∈ PNc be an extreme point with m = minj ϕj and M = maxj ϕj . First, if
0 < M − m < 2π, then (1 ± ε)ϕ ∈ PNc for sufficiently small ε > 0, contradicting extremality; and
ϕ = 0 (M = m = 0) achieves the strict minimum f (0) = 0. Hence any maximizer extreme point
satisfies M − m = 2π. Second, suppose ϕ has at least one coordinate ϕr ∈ (m, M ) strictly between
m and M . Perturbing ϕr 7→ ϕr ± (Nc − 1)ε and all remaining Nc − 1 coordinates by ∓ε preserves
P
ϕj = 0 and keeps M − m = 2π invariant (hence stays in PNc for small ε > 0), so ϕ is not an
extreme point. Therefore every maximizing extreme point of PNc has all coordinates in {m, M }
with M − m = 2π. If k ∈ {0, . . . , Nc } coordinates equal M and Nc − k equal m = M − 2π, then
P
ϕj = 0 forces M = 2π(Nc − k)/Nc and m = −2πk/Nc , yielding

P

Nc
X
j=1

ϕ2j = 4π 2

k(Nc − k)
⌊Nc /2⌋⌈Nc /2⌉
≤ 4π 2
.
Nc
Nc

Conversely, for the central matrix Uk = e−2πik/Nc INc ∈ SU(Nc ) with k = ⌊Nc /2⌋, every lift
P
P
has ϕj = 2π(nj − k/Nc ) with nj ∈ Z and
nj = k; minimizing (nj − k/Nc )2 forces nj ∈
{0, 1} (if na − nb ≥ 2, shifting (na − 1, nb + 1) strictly lowers the sum), attaining 4π 2 k(Nc −
k)/Nc identically. This proves (22). Comparison (23) and the integer maximum over k are
machine-checked in Lean 4 (Theorems weyl_vertex_max, diameter_le_bonnet_myers, and
diameter_ratio_gt_half_even).

5

Holley–Stroock Perturbation and Exact All-Nc Wilson Plaquette Oscillation

5.1

Self-Contained Holley–Stroock Perturbation Theorem

Theorem 5.1 (Self-Contained Holley–Stroock LSI Perturbation on B). Let Φ : B → R be bounded
measurable with oscillation osc(Φ) := supB Φ − inf B Φ < ∞, and define the Gibbs probability
11

(a) Tensorized αtens vs.\ Direct αRCD(|E|)
⋅

Bonnet--Myers diamBM/π = √ 4(Nc2 − 2)/Nc
Exact Weyl alcove diam(SU(Nc), g2)/π

⋅

⋅

1.0

Diameter / π (metric g2 = −2 tr)

Certified Haar LSI constant (c = 2)

1.1

(b) Exact SU(Nc) Diameter vs. Bonnet--Myers

7

SU(2): αtens = 3/2 2/4
SU(3): αtens = 8/7 3/4
SU(4): αtens = 15/14 4/4
αRCD(|E|) (direct RCD(K, N))
v1 baseline Nc/4

0.9
0.8
0.7
0.6
0.5

6
Ratio → 1/√ 2

5
4
3
2

2

4

6

8

10

12

14

Number of lattice bonds |E|

16

2

3

Exact equality (2π) at SU(2)
4
5
6
7
8
Color rank Nc

9

10

11

12

2

c −1 Nc
Figure 1: (a) Volume-independent tensorized Haar LSI constant αtens (Nc , c = 2) = N
Nc2 −2 4
(solid lines) compared against the direct RCD(K, N ) bound αRCD (Nc , c = 2, |E|) (dashed curves
with markers) and the v1 N = ∞ baseline Nc /4 (dotted lines). (b) Exact Weyl-alcove diameter
diam(SU(N
c ), g2 )/π (Theorem 4.4) compared against the synthetic Bonnet–Myers upper bound
p
2 − 2)/N for N = 2, . . . , 12, illustrating exact equality at SU(2) and asymptotic sharpening
4(N
c
c
√ c
1/ 2.

Table 1: Exact volume-independent tensorized LSI αtens vs. direct αRCD (|E| = 4) (c = 2) and
Weyl-alcove vs. Bonnet–Myers diameters for SU(Nc ), certified with strict outward rounding (‘.lo‘
floored, ‘.hi‘ ceiled) in src/exact_verify.py.
Nc

dim G

αtens

αRCD (|E|=4)

diamexact /π [lo, hi]

diamBM /π [lo, hi]

Exact Ratio2

2
3
4
5
6
8

3
8
15
24
35
63

3/4
6/7
15/14
30/23
105/68
63/31

6/11
24/31
60/59
24/19
210/139
504/251

[2.000000, 2.000000]
[2.309401, 2.309402]
[2.828427, 2.828428]
[3.098386, 3.098387]
[3.464101, 3.464102]
[4.000000, 4.000000]

[2.000000, 2.000000]
[3.055050, 3.055051]
[3.741657, 3.741658]
[4.289522, 4.289523]
[4.760952, 4.760953]
[5.567764, 5.567765]

1
4/7
4/7
12/23
9/17
16/31

measure dµ = Z −1 e−Φ dν̄, Z = B e−Φ dν̄. Then µ satisfies LSI(α) (together with Poincaré,
Talagrand T2 , and Herbst concentration (21)) with the volume-independent baseline constant
R

α = αtens (Nc , c) e− osc(Φ) =

Nc2 − 1 Nc − osc(Φ)
·
e
.
Nc2 − 2 2c

(24)

Proof. Recall the Rothaus variational identity for relative entropy [2, Lemma 5.1.7]: for any
non-negative g ∈ L1 (µ),
Entµ (g) = inf

Z

t>0 B

ψ(g, t) dµ,

ψ(u, t) := u log(u/t) − u + t ≥ 0.

Indeed, for t > 0 and ḡ = g dµ > 0, ψ(g, t) dµ − Entµ (g) = ḡ log(ḡ/t) − ḡ + t = ψ(ḡ, t) ≥ 0,
with equality at t = ḡ. Setting m = inf Φ, M = sup Φ, g = f 2 , and choosing t = Eν̄ [f 2 ] gives
R

Entµ (f 2 ) ≤

Z
B

ψ f 2 , Eν̄ [f 2 ]

R

 e−Φ

Z

dν̄ ≤

e−m
Z

Z
B

ψ f 2 , Eν̄ [f 2 ] dν̄ =


e−m
Entν̄ (f 2 ).
Z

Applying Theorem 4.3(i) to ν̄ and using 1 ≤ ZeM (Z −1 e−Φ ) pointwise yields
Entµ (f 2 ) ≤

e−m
2
·
Z αtens

Z
B

|∇f |2 dν̄ ≤

e−m
2
·
· ZeM
Z αtens
12

Z
B

|∇f |2 dµ =

2

Z

αtens e−(M −m)

B

|∇f |2 dµ,

where the partition function Z cancels identically (machine-checked in Lean 4: holley_stroo
ck_algebraic). Poincaré and Herbst concentration follow directly from LSI(α). For Talagrand
T2 (α), note that since Φ is bounded measurable, µ is mutually absolutely continuous with ν̄ on the
RCD(K, N ) space (B, dB , ν̄); therefore the Hopf–Lax descending-slope / local-slope identification
|∇− Qt f | = |∇Qt f | holds ν̄-a.e. and hence µ-a.e., validating Gigli–Ledoux [16, Theorem 1.2] for
µ.

5.2

Exact All-Nc Wilson Plaquette Oscillation

On a lattice with plaquette set P, the Wilson action SW (U ) = β p∈P ϕW (Up ) is built from the
gauge-invariant single-plaquette potential ϕW (U ) := 1 − N1c Re tr(U ) on G = SU(Nc ). Because
−INc ∈
/ SU(Nc ) when Nc is odd (in particular for physical QCD, Nc = 3), the naive oscillation
bound osc(ϕW ) ≤ 2 is strictly loose for all odd Nc .
P

Theorem 5.2 (Exact All-Nc Wilson Plaquette Oscillation). For every integer Nc ≥ 2, the exact
oscillation ω(Nc ) := oscU ∈SU(Nc ) (ϕW (U )) of ϕW (U ) = 1 − N1c Re tr(U ) is
ω(Nc ) =


2,

Nc even,

1 + cos(π/N ),
c

Nc odd.

(25)

In particular, for SU(3) every U ∈ SU(3) with eigenvalues eiθ1 , eiθ2 , eiθ3 (θ1 + θ2 + θ3 = 0) satisfies
the exact algebraic sum-of-squares identity
Re tr(U ) +

i
1h
3
= (1 + cos θ1 + cos θ2 )2 + (sin θ1 − sin θ2 )2 ≥ 0,
2
2

(26)

with equality if and only if U = e±2πi/3 I3 ∈ Z(SU(3)), giving ω(3) = 32 .
c
Proof. Since Re tr(U ) = N
j=1 cos θj ≤ Nc with equality at U = INc (ϕW (INc ) = 0), we have
ω(Nc ) = 1 − N1c minU ∈SU(Nc ) Re tr(U ).
Case 1: Nc even. Then det(−INc ) = (−1)Nc = +1, so −INc ∈ SU(Nc ) attains Re tr(−INc ) =
−Nc , giving ω(Nc ) = 2.
Case 2: Nc = 3 (algebraic SOS certificate). Writing cj = cos θj , sj = sin θj , and cos θ3 =
cos(−(θ1 + θ2 )) = c1 c2 − s1 s2 , direct expansion using c21 + s21 = c22 + s22 = 1 gives

P

(1 + c1 + c2 )2 + (s1 − s2 )2 = 1 + (c21 + s21 ) + (c22 + s22 ) + 2c1 + 2c2 + 2(c1 c2 − s1 s2 )
= 3 + 2(c1 + c2 + cos θ3 ) = 2 Re tr(U ) + 3.
Dividing by 2 proves (26). Equality holds iff 1 + c1 + c2 = 0 and s1 = s2 , which under
c2j + s2j = 1 forces c1 = c2 = − 21 and hence θ1 = θ2 = θ3 = ±2π/3 (mod 2π), i.e. U = e±2πi/3 I3
(machine-checked over Z in Lean 4: su3_wilson_sos_identity, su3_wilson_lower_bound, and
su3_wilson_equality_forces_center).
P c
Case 3: General odd Nc ≥ 3. Minimize F (θ) = N
j=1 cos θj over the compact torus {θ ∈
PNc
N
c
(R/2πZ) : j=1 θj ≡ 0 (mod 2π)}. By Lagrange multipliers, every critical point satisfies
sin θj = λ for all j, so there exists α ∈ [−π/2, π/2] such that each θj equals either α or π − α
(mod 2π). Let k ∈ {0, . . . , Nc } be the number of indices with θj ≡ α. Since cos(π − α) = − cos α,
F (θ) = (2k − Nc ) cos α.
• If 1 ≤ k ≤ Nc − 1, then 2k − Nc is an odd integer with |2k − Nc | ≤ Nc − 2, so |F (θ)| ≤ Nc − 2.
• If k ∈ {0, Nc }, all eigenvalues are equal: θj ≡ α0 with Nc α0 ∈ 2πZ, so α0 = 2πr/Nc (r ∈ Z).
Since Nc is odd, minr cos(2πr/Nc ) is achieved at r = (Nc ± 1)/2, giving F (θ) = −Nc cos(π/Nc ).
Because cos x ≥ 1 − x2 /2 for all x ∈ R and π 2 < 10 < 4Nc for every Nc ≥ 3 (Lean 4:
odd_nc_pi_sq_dominance),
Nc cos(π/Nc ) ≥ Nc −
13

π2
> Nc − 2,
2Nc

2.0
1.9
1.8
1.7
1.6

ω(3)/ =even3/2
Naive
Nc bound ω = 2
Even Nc: exact ω(Nc) = 2
Odd Nc: exact ω(Nc) = 1 + cos(π/Nc)

SU(3) exact SOS:

1.5
2

3

4

5

6

7

Color rank Nc

8

9

10

(b) SU(3) Wilson LSI: v2 Sharpening \& Volume Decay

100

Certified SU(3) LSI constant α(β) (c = 2)

Single-plaquette oscillation ω(Nc)

(a) Exact Wilson Plaquette Oscillation ω(Nc)

11

10−2

10−4

10−6
v2 exact: || = 1 (single plaq., |E| = 4)
v2 exact: || = 2 (2-plaq. block, |E| = 6)
v2 exact: || = 4 (2 × 2 torus, |E| = 8)
v1 baseline (ω = 2, N = ∞)

10−8
0.0

0.5

1.0

1.5

Inverse coupling β

2.0

2.5

Figure 2: (a) Exact single-plaquette Wilson oscillation ω(Nc ) (Theorem 5.2), highlighting the
SU(3) sum-of-squares value ω(3) = 3/2 vs. the even-Nc / naive bound 2. (b) Certified SU(3)
Wilson LSI constants α(β) (c = 2) on a single plaquette (|P| = 1), 2-plaquette block (|P| = 2),
and 2 × 2 torus (|P| = 4), comparing v2 tensorized exact bounds (solid) against v1 baselines
(dotted).
so −Nc cos(π/Nc ) strictly dominates every critical point with 1 ≤ k ≤ Nc − 1.
minU ∈SU(Nc ) Re tr(U ) = −Nc cos(π/Nc ) and ω(Nc ) = 1 + cos(π/Nc ).

Hence

Corollary 5.3 (Certified Finite-Volume Wilson LSI and Honest Volume-Scaling Diagnosis).
For
P
−β

ϕ

(U )

p
p∈P W
any inverse coupling β ≥ 0 and the Wilson lattice gauge measure dµW,β = Z −1 e
dν̄
on B (with |P| plaquettes, c = 2), Theorem 5.1 and Theorem 5.2 give the unconditional finitevolume LSI constant
N 2 − 1 Nc −β ω(Nc ) |P|
·
e
.
(27)
αW (β) ≥ c2
Nc − 2 4

For SU(3), using exact ω(3) = 3/2 together with the volume-independent tensorized factor
8/7 improves the naive v1 bound 34 e−2β|P| by the exact factor 87 e+β|P|/2 (and for SU(2) by the
volume-independent
factor 3/2). However, on a d-dimensional torus Λ = (Z/LZ)d (L ≥ 3),
d d
|P| = 2 L , so (27) decays exponentially in Ld . Thus Holley–Stroock applied directly to the global
Wilson action yields a strictly finite-volume bound; volume-uniform LSIs at weak coupling require
multiscale/conditional fiber decompositions where each fiber potential has O(1) oscillation, which
lie outside the scope of this paper.

6

Exact Calibration Shadows: Gross Optimizers and Z2 -Quotient
Preservation

To eliminate any convention drift in Definition 4.2 and illustrate quotient stability in an exact
finite-dimensional setting, we record two exact benchmark theorems (replacing v1’s floating-point
numerical checks):
Proposition
6.1 (Exact Gaussian Gross-Optimizer Saturation). On (R, | · |, γK ) with dγK (x) =
p
2 /2
−Kx
K/(2π) e
dx (K > 0, satisfying CD(K, ∞)), the Gross optimizer family ft (x) = etx/2
(t ̸= 0) satisfies identically
EntγK (ft2 ) =

t2 t2 /(2K)
e
,
2K

Z

t2 2
|ft′ (x)|2 dγK (x) = et /(2K) ,
4

R

2 |ft′ |2 dγK
= K.
EntγK (ft2 )
R

Hence Definition 4.2 has sharp Bakry–Émery normalization α = K (not 2K or K/2).
14

Table 2: Certified outward-rounded Wilson LSI lower bounds (c = 2, using αtens ) on small
lattice blocks from src/exact_verify.py (all ‘.lo‘ strictly floored, ‘.hi‘ strictly ceiled; Boostlo is
lo
hi
computed from exact unrounded rational brackets αv2,exact
/αv1,exact
prior to 6-decimal display).
lo
At β = 2 on the 2 × 2 torus, Boost = 62.3978× while αv2 ∈ [5 × 10−6 , 6 × 10−6 ], directly
illustrating the exponential volume-decay regime of Corollary 5.3.
Geometry
Single plaquette
Single plaquette
Single plaquette
Single plaquette
Single plaquette
Single plaquette
2-plaquette block
2-plaquette block
2-plaquette block
2 × 2 torus
2 × 2 torus

(|E|, |P|)

Nc

β

ω(Nc )

lo
αv2

hi
αv1

Boostlo

(4, 1)
(4, 1)
(4, 1)
(4, 1)
(4, 1)
(4, 1)
(6, 2)
(6, 2)
(6, 2)
(8, 4)
(8, 4)

2
2
2
3
3
3
3
3
3
3
3

1/2
1
2
1/2
1
2
1/2
1
2
1/2
1

2
2
2
3/2
3/2
3/2
3/2
3/2
3/2
3/2
3/2

0.275909
0.101501
0.013736
0.404885
0.191254
0.042674
0.191254
0.042674
0.002124
0.042674
0.002124

0.183940
0.067668
0.009158
0.275910
0.101502
0.013737
0.101502
0.013737
0.000252
0.013737
0.000252

1.4999×
1.4999×
1.4999×
1.4674×
1.8842×
3.1066×
1.8842×
3.1066×
8.4446×
3.1066×
8.4446×

Proposition 6.2 (Exact Discrete Z2 -Quotient Energy/Measure Correspondence). For every
m ≥ 1 and every real-valued quotient function g : {0, . . . , m − 1} → R, define its mirror-even lift
g̃ : Z/(2m)Z → R by g̃(i) = g(i) for 0 ≤ i < m and g̃(i) = g(2m − 1 − i) for m ≤ i < 2m. Then
2m−1
X
i=0

g̃(i) = 2

m−1
X
i=0

g(i),

2m−1
X

2

g̃((i + 1) mod 2m) − g̃(i)

i=0

=2

m−2
X

2

g(i + 1) − g(i) .

(28)

i=0

Proof. Splitting the sum over {0, . . . , m − 1} and {m, . . . , 2m − 1} and reversing the second block
gives the sum identity directly; because g̃(m) = g(m − 1) = g̃(m − 1) and g̃(0) = g(0) = g̃(2m − 1),
both reflection-boundary differences vanish identically, giving the energy identity (the integervalued specialization g : {0, . . . , m − 1} → Z is machine-checked for all m ≥ 1 in Lean 4:
z2_quotient_sum_exact and z2_quotient_dirichlet_exact). Passing to normalized uniform
measures on Z/(2m)Z and its Z2 -quotient {0, . . . , m − 1}, both the entropy Ent(g̃ 2 ) = Ent(g 2 )
and Dirichlet energy E(g̃) = E(g) are preserved identically, so any LSI on the covering cycle
descends with unchanged constant to the quotient.

7

Formal Verification, Zero-Float Certification, and Formalization Boundary

Every algebraic, combinatorial, spectral, and discrete-geometric component of this manuscript
is backed by two independent, deterministic, zero-float artifacts in the public MIT repository
lluiseriksson/lattice-gauge-orbit-ricci-lsi-v2 (release tag v1.0.3, continuous integration green on both main and v1.0.3):
1. Standalone Zero-Mathlib Lean 4.36.0 Formalization (lean/LatticeGaugeOrbitRicci.
lean and lean/AuditAxioms.lean): Compiles cleanly under lean -DwarningAsError=true
using Lean 4.36.0 core only (zero Mathlib, zero external packages, zero sorry, zero warnings, zero native_decide). All 41 audited theorems listed verbatim in Appendix A pass
#print axioms strictly within [propext, Classical.choice, Quot.sound] (with 5 purely
algebraic/decidable theorems using zero axioms).
2. AST-Audited Zero-Float Exact Rational/Symbolic Python/SymPy Suite (src/ast_
zero_float_audit.py, src/exact_verify.py, tests/test_lattice_gauge_orbit_ricci
.py): An AST auditor guarantees zero floating-point literals, zero float()/evalf()/round()
calls, and zero imports of math, numpy, scipy, or decimal. All 5 exact suites and 7/7 pytest
15

Table 3: Explicit Formalization and Verification Boundary for ARR-2026-7709A2RGAP84Y9YZ
v2 (Lean indices match Appendix A verbatim).
Mathematical Component

Verification Layer

Exact Scope / Imported Input

Rational order, Killing trace
Bgl , Bsu ,
metric square
(Thms. 2.1–2.2)
Sharp sectional range 0 ≤
1
(Thm. 2.3)
KG ≤ 2c

Lean 4.36.0 (#1–#10)
+ Zero-Float SymPy
(SU(2/3/4))
Lean 4.36.0 (#11–#18) +
Zero-Float SymPy

Covariant Hodge splitting
&
Faddeev–Popov
∆U
(Thm. 3.1, Ex. 3.3)

Lean 4.36.0 (#19–#24) +
Zero-Float SymPy (2 × 2
torus)

Orbit stratification, dim Breg ,
codim Ared (Thm. 3.2)

Lean 4.36.0 (#25–#27) +
Prose proof

RCD(K, N ) & tensorized LSI
/ T2 / Herbst (Thms. 4.1–4.3)

Cited peer-reviewed theorems + Lean 4.36.0 (#28–
#31)

Holley–Stroock & all-Nc Wilson oscillation (Thms. 5.1–
5.2)

Lean 4.36.0 (#32–#36) +
Zero-Float SymPy

Exact SU(Nc ) diameter vs.
Bonnet–Myers (Thm. 4.4)

Lean 4.36.0 (#37–#39) +
Zero-Float SymPy

Gross Gaussian & discrete Z2
shadows (Props. 6.1–6.2)

Lean 4.36.0 (#40–#41) +
Zero-Float SymPy

Exact matrix trace & scaling identities in Lean; Milnor’s RicG = − 41 B
cited [19].
Spectral commutator bound &
SU(2/3) witnesses in Lean; unitary
spectral theorem cited in prose.
Exact adjunction, orthogonality,
PSD, kernel equivalence, bouquet
witness in Lean; holonomy path
transport in prose.
Dimension, codimension, and torus
Betti bounds in Lean; spectral freeness & Levi classification in prose.
c
αtens ≥ αRCD (|E|) > N
2c & strict
dominance in Lean; quotient stability [15], globalization [6], Bakry–
Émery & tensorization [2], T2 [16]
cited.
Algebraic HS rule, SU(3) SOS certificate, and rational 3152 < 10 ·
1002 , 10 < 4Nc in Lean; Rothaus
identity, π < 3.15, cos x ≥ 1 − x2 /2
& Lagrange multipliers in prose.
Vertex maximization & ratio bounds
in Lean; Weyl-alcove geodesic lift in
prose.
Integer Z2 sum & energy identities
in Lean; exact symbolic Gaussian
integrals in SymPy.

-W error tests execute cleanly and emit data/verification_certificates.json using exact
Fraction, integer Newton square roots, Machin rational π-brackets, and SymPy symbolic
integration, with strict outward rounding on every table entry.
To ensure complete transparency, Table 3 records the exact verification boundary between
Lean 4.36.0 machine-checked proofs (indexed identically to Appendix A, #1–#41), zero-float
SymPy certificates, and analytical theorems cited from peer-reviewed literature.

A

Verbatim Index of All 41 Audited Lean 4.36.0 Theorems

Every theorem below is defined in lean/LatticeGaugeOrbitRicci.lean and audited in
lean/AuditAxioms.lean under Lean 4.36.0 with -DwarningAsError=true and zero Mathlib
imports:
1. Q.le_trans — Transitivity of exact rational inequality ≤q .
2. Q.mul_le_mul_of_nonneg_left — Order preservation under non-negative rational multiplication.
3. matTr_mul_comm — Cyclicity tr(AB) = tr(BA) for arbitrary n × n integer matrices.
4. killingGL_exact — All-Nc identity Bgl(n) (X, Y ) = 2n tr(XY ) − 2 tr(X) tr(Y ).
5. killingSU_exact — Traceless specialization Bsu(n) (X, Y ) = 2n tr(XY ).
6. einsteinConst_scaling — Metric rescaling law λ(Nc , kc) = k −1 λ(Nc , c).
7. convention_c2 — λ(Nc , 2) = Nc /4.
8. convention_c1 — λ(Nc , 1) = Nc /2.
9. convention_cNc — λ(Nc , Nc ) = 1/2.

16

10. convention_killing — λ(Nc , 2Nc ) = 1/4.
P
P
P
11. spectral_commutator_bound — All-Nc bound (λi − λj )2 wij ≤ 2( λ2r )( wij ).
12. spectral_commutator_nonneg — Non-negativity of bi-invariant sectional curvature.
13. spectral_commutator_root_tight — Exact equality witness on root su(2) plane.
14. su2_eps_antisymm — Total antisymmetry of SU(2) Levi-Civita structure constants.
P
15. su2_casimir_exact — Exact contraction c,d εacd εbcd = 2δab .
16. su3_casimir_rational_part — Exact SU(3) Gell-Mann
√ Casimir rational component = 12δab .
17. su3_casimir_irrational_part — Exact vanishing of 3-component in SU(3) Casimir.
18. su3_cartan_flat_and_root_max — Exact SU(3) extremes K(T3 , T8 ) = 0 and K(T1 , T2 ) = 1/4.
19. covDiff_adj_covDiv — Exact discrete covariant adjunction ⟨dU ξ, X⟩E = ⟨ξ, d∗U X⟩V .
20. hodge_orthogonality — Orthogonal Hodge splitting im(dU ) ⊥ ker(d∗U ).
21. faddeevPopov_symm — Symmetry of the covariant Faddeev–Popov Laplacian ∆U = d∗U dU .
22. faddeevPopov_quad_nonneg — Quadratic form identity ⟨ξ, ∆U ξ⟩ = ∥dU ξ∥2 ≥ 0.
23. faddeevPopov_ker_iff — Exact kernel equivalence ∆U ξ = 0 ⇐⇒ dU ξ = 0.
24. bouquetSU2Irr_faddeevPopov_pos — Concrete irreducible 2-loop SU(2) witness ⟨ξ, ∆U ξ⟩ ≥ 2∥ξ∥2 .
25. dimBReg_eq_dimA_sub_dimG — Regular dimension identity dim Breg + |V | dim G = dim A.
26. codimRed_ge_two — Reducible codimension lower bound 2(b1 − 1)(Nc − 1) ≥ 2(Nc − 1) ≥ 2.
27. torus_betti_ge_five — Periodic torus Betti bound b1 ((Z/LZ)d ) = (d − 1)Ld + 1 ≥ 5.
28. alphaZero_gt_einstein — Strict finite-dimensional Bakry–Émery gain αRCD (Nc , c, |E|) > Nc /(2c).
29. alphaZero_antitone_edges — Exact antitonicity of αRCD in edge count |E|.
30. alphaTens_ge_alphaZero — Volume-independent dominance αtens (Nc , c) ≥ αRCD (Nc , c, |E|).
31. alphaTens_gt_alphaZero_of_edges_ge_two — Strict dominance αtens (Nc , c) > αRCD (Nc , c, |E|) for
all |E| ≥ 2.
32. holley_stroock_algebraic — Exact partition-function cancellation in Holley–Stroock composition.
33. su3_wilson_sos_identity — Exact scaled polynomial sum-of-squares identity for SU(3) Wilson
plaquette.
34. su3_wilson_lower_bound — Non-negativity of SU(3) plaquette excess over −3/2.
35. su3_wilson_equality_forces_center — Exact characterization of central minimizers 2c1 = 2c2 =
−S.
36. odd_nc_pi_sq_dominance — Exact rational certificate 3152 < 10 · 1002 and 10 < 4Nc (Nc ≥ 3).
37. weyl_vertex_max — Discrete quadratic maximum k(Nc − k) ≤ ⌊Nc /2⌋⌈Nc /2⌉.
38. diameter_le_bonnet_myers — Exact comparison 2⌊Nc /2⌋⌈Nc /2⌉ ≤ Nc2 − 2 (equality iff Nc = 2).
39. diameter_ratio_gt_half_even — Asymptotic lower floor diam2exact / diam2BM > 1/2 for even Nc .
40. z2_quotient_sum_exact — Exact discrete Z2 -quotient measure/sum correspondence.
41. z2_quotient_dirichlet_exact — Exact discrete Z2 -quotient Dirichlet energy preservation.

References
[1] Luigi Ambrosio, Nicola Gigli, and Giuseppe Savaré. Metric measure spaces with Riemannian
Ricci curvature bounded from below. Duke Mathematical Journal, 163(7):1405–1490, 2014.
[2] Dominique Bakry, Ivan Gentil, and Michel Ledoux. Analysis and Geometry of Markov Diffusion Operators, volume 348 of Grundlehren der mathematischen Wissenschaften. Springer,
2014.
[3] Tadeusz Balaban. Large field renormalization II. Localization, exponentiation, and bounds
for the R operation. Communications in Mathematical Physics, 122(3):355–392, 1989.
[4] Arthur L. Besse. Einstein Manifolds. Springer, 1987.
[5] Albrecht Böttcher and David Wenzel. The Frobenius norm and the commutator. Linear
Algebra and its Applications, 429(8–9):1864–1885, 2008.
[6] Fabio Cavalletti and Emanuel Milman. The globalization theorem for the curvature-dimension
condition. Inventiones Mathematicae, 226(1):1–137, 2021.
17

[7] Fabio Cavalletti and Andrea Mondino. Sharp geometric and functional inequalities in metric
measure spaces with lower Ricci curvature bounds. Geometry & Topology, 21(1):603–645,
2017.
[8] Matthias Erbar, Kazumasa Kuwada, and Karl-Theodor Sturm. On the equivalence of the
entropic curvature-dimension condition and Bochner’s inequality on metric measure spaces.
Inventiones Mathematicae, 201(3):993–1071, 2015.
[9] Lluis Eriksson. From uniform log-sobolev inequality to mass gap for lattice Yang–Mills at
weak coupling: a conditional and windowed assembly. AIRR.SCIENCE Record ARR-20262MF2AYPVBX9V5T7Y, https://airr.science/papers/ARR-2026-2MF2AYPVBX9V5T7Y/,
2026.
[10] Lluis Eriksson. Geodesic convexity and structural limits of curvature methods for the Yang–
Mills mass gap on the lattice. AIRR.SCIENCE Record ARR-2026-4F24313TF996VSTG,
https://airr.science/papers/ARR-2026-4F24313TF996VSTG/, 2026.
[11] Lluis Eriksson. Integrated cross-scale derivative bounds for Wilson lattice gauge theory:
Closing the log-sobolev gap. AIRR.SCIENCE Record ARR-2026-62METTRRHF9Q081B,
https://airr.science/papers/ARR-2026-62METTRRHF9Q081B/, 2026.
[12] Lluis Eriksson. Large-field suppression for lattice gauge theories: From Balaban’s renormalization group to conditional concentration. AIRR.SCIENCE Record ARR-20261KD8YWD6KE8SKTHQ, https://airr.science/papers/ARR-2026-1KD8YWD6KE8SK
THQ/, 2026.
[13] Lluis Eriksson. Residual derivative bounds and windowed uniform log-sobolev inequality
for SU(Nc ) lattice Yang–Mills at weak coupling. AIRR.SCIENCE Record ARR-20261M72VBGYEF9TX8KW, https://airr.science/papers/ARR-2026-1M72VBGYEF9TX8K
W/, 2026.
[14] Lluis Eriksson. Uniform log-sobolev inequality and mass gap for lattice Yang–Mills theory: A
conditional reduction. AIRR.SCIENCE Record ARR-2026-3TG8KQ8WTF9M4SP7, https:
//airr.science/papers/ARR-2026-3TG8KQ8WTF9M4SP7/, 2026.
[15] Fernando Galaz-García, Martin Kell, Andrea Mondino, and Gerardo Sosa. On quotients of
spaces with Ricci curvature bounded below. Journal of Functional Analysis, 275(6):1368–1446,
2018.
[16] Nicola Gigli and Michel Ledoux. From log Sobolev to Talagrand: a quick proof. Discrete
and Continuous Dynamical Systems, 33(5):1927–1935, 2013.
[17] Arthur Jaffe and Edward Witten. Quantum Yang–Mills theory. In The Millennium Prize
Problems, pages 129–152. Clay Mathematics Institute and American Mathematical Society,
2006.
[18] John Lott and Cédric Villani. Ricci curvature for metric-measure spaces via optimal transport.
Annals of Mathematics, 169(3):903–991, 2009.
[19] John Milnor. Curvatures of left invariant metrics on Lie groups. Advances in Mathematics,
21(3):293–329, 1976.
[20] Barrett O’Neill. The fundamental equations of a submersion. Michigan Mathematical Journal,
13(4):459–469, 1966.
[21] Felix Otto and Cédric Villani. Generalization of an inequality by Talagrand and links with
the logarithmic Sobolev inequality. Journal of Functional Analysis, 173(2):361–400, 2000.
18

[22] Karl-Theodor Sturm. On the geometry of metric measure spaces. I and II. Acta Mathematica,
196(1):65–131, 133–177, 2006.
[23] Kenneth G. Wilson. Confinement of quarks. Physical Review D, 10(8):2445–2459, 1974.

19

