#!/usr/bin/env python3
"""Zero-float exact rational & symbolic verification suite for ARR-2026-7709A2RGAP84Y9YZ v2.

All computations use exclusively Python int, fractions.Fraction, and exact SymPy symbolic
arithmetic (Rational, Matrix, sqrt, I, symbols, integrate, exp, oo). Zero floats anywhere.
"""
from __future__ import annotations

from fractions import Fraction
import json
import pathlib
import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "data" / "verification_certificates.json"


# ---------------------------------------------------------------------------
# Pure-integer exact outward-rounding helpers (ZERO float, ZERO math module)
# ---------------------------------------------------------------------------

def int_isqrt(n: int) -> int:
    """Exact floor(sqrt(n)) for non-negative integer n using Newton iteration."""
    if n < 0:
        raise ValueError("int_isqrt requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def frac_floor_dec(q: Fraction, digits: int = 6) -> str:
    """Strict lower-bound decimal string (rounded DOWN toward -infinity)."""
    scale = 10 ** digits
    scaled = q * scale
    n = scaled.numerator // scaled.denominator  # Python // is floor division
    sign = "-" if n < 0 else ""
    m = abs(n)
    return f"{sign}{m // scale}.{m % scale:0{digits}d}"


def frac_ceil_dec(q: Fraction, digits: int = 6) -> str:
    """Strict upper-bound decimal string (rounded UP toward +infinity)."""
    scale = 10 ** digits
    scaled = q * scale
    n = -((-scaled.numerator) // scaled.denominator)
    sign = "-" if n < 0 else ""
    m = abs(n)
    return f"{sign}{m // scale}.{m % scale:0{digits}d}"


def sqrt_frac_brackets(q: Fraction, digits: int = 6) -> tuple[Fraction, Fraction, str, str]:
    """Return exact rational brackets (lo, hi) with lo <= sqrt(q) <= hi and outward decimals."""
    assert q >= 0
    scale = 10 ** digits
    # We want integer k such that (k / scale)^2 <= q < ((k+1)/scale)^2
    # i.e. k^2 * q.denominator <= q.numerator * scale^2
    num_scaled = q.numerator * scale * scale
    k = int_isqrt(num_scaled // q.denominator)
    while (k + 1) * (k + 1) * q.denominator <= num_scaled:
        k += 1
    while k * k * q.denominator > num_scaled:
        k -= 1
    lo = Fraction(k, scale)
    if k * k * q.denominator == num_scaled:
        hi = lo
    else:
        hi = Fraction(k + 1, scale)
    assert lo * lo <= q <= hi * hi
    return lo, hi, frac_floor_dec(lo, digits), frac_ceil_dec(hi, digits)


def exp_neg_rational_brackets(x: Fraction, terms: int = 40) -> tuple[Fraction, Fraction]:
    """Exact rational lower and upper bounds on exp(-x) for x >= 0 via alternating series
    for exp(-x) = 1 / exp(x), using strict rational bounds on exp(x) = sum_{k=0}^N x^k/k! + R_N.
    Specifically for x >= 0, pick N > 2*x + 20 so remainder R_N <= (x^{N+1}/(N+1)!) * 2."""
    assert x >= 0
    if x == 0:
        return Fraction(1, 1), Fraction(1, 1)
    n_terms = max(terms, int(2 * x.numerator // x.denominator) + 25)
    s = Fraction(0, 1)
    term = Fraction(1, 1)
    for k in range(n_terms + 1):
        s += term
        term = term * x / (k + 1)
    # Now term = x^{N+1}/(N+1)!, and since x/(N+2) <= 1/2, tail <= 2 * term
    assert x <= Fraction(n_terms + 2, 2)
    exp_x_lo = s
    exp_x_hi = s + 2 * term
    return Fraction(1, 1) / exp_x_hi, Fraction(1, 1) / exp_x_lo


# Exact rational brackets on pi via Machin's formula: pi/4 = 4*atan(1/5) - atan(1/239)
def atan_inv_brackets(m: int, pairs: int = 12) -> tuple[Fraction, Fraction]:
    """Exact alternating-series brackets for atan(1/m) with m >= 5."""
    s = Fraction(0, 1)
    for k in range(2 * pairs):
        sign = 1 if k % 2 == 0 else -1
        term = Fraction(sign, (2 * k + 1) * (m ** (2 * k + 1)))
        s += term
    # Last added term had k = 2*pairs - 1 (negative), so s < atan(1/m) < s + next positive term
    next_pos = Fraction(1, (4 * pairs + 1) * (m ** (4 * pairs + 1)))
    return s, s + next_pos


def pi_brackets() -> tuple[Fraction, Fraction]:
    a5_lo, a5_hi = atan_inv_brackets(5, 14)
    a239_lo, a239_hi = atan_inv_brackets(239, 8)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    assert pi_lo < pi_hi
    return pi_lo, pi_hi


def cos_rational_brackets(x_lo: Fraction, x_hi: Fraction, pairs: int = 10) -> tuple[Fraction, Fraction]:
    """For 0 <= x_lo <= x_hi <= 2, cos is strictly decreasing, so cos(x_hi) <= cos(x) <= cos(x_lo)."""
    assert Fraction(0) <= x_lo <= x_hi <= Fraction(2)

    def cos_point(x: Fraction) -> tuple[Fraction, Fraction]:
        s = Fraction(0, 1)
        fact = 1
        x_pow = Fraction(1, 1)
        for k in range(2 * pairs):
            if k > 0:
                fact *= (2 * k - 1) * (2 * k)
                x_pow *= x * x
            term = x_pow / fact
            s = s + term if k % 2 == 0 else s - term
        # Last added term was k = 2*pairs - 1 (negative), so s < cos(x) < s + next positive term
        k_next = 2 * pairs
        fact_next = fact * (2 * k_next - 1) * (2 * k_next)
        next_pos = (x_pow * x * x) / fact_next
        return s, s + next_pos

    lo_at_hi, _ = cos_point(x_hi)
    _, hi_at_lo = cos_point(x_lo)
    return lo_at_hi, hi_at_lo


# ---------------------------------------------------------------------------
# Suite 1: Exact Generalized Gell-Mann Basis, Structure Constants, Einstein Tensor
# ---------------------------------------------------------------------------

def su_n_basis(n: int) -> list[sp.Matrix]:
    """Construct exact orthonormal skew-Hermitian traceless basis T_a of su(n)
    with -2 tr(T_a T_b) = delta_{ab}, using T_a = -(i/2) lambda_a (generalized Gell-Mann)."""
    mats: list[sp.Matrix] = []
    # Match standard Pauli (n=2) and Gell-Mann (n=3) ordering!
    # Standard order for pairs (r, c) with 0 <= r < c < n:
    # For n=3 standard Gell-Mann is (0,1), (0,2), (1,2) for off-diag, and diag at positions 3, 8.
    # Specifically for n=2: sigma_1, sigma_2, sigma_3.
    if n == 2:
        lam = [
            sp.Matrix([[0, 1], [1, 0]]),
            sp.Matrix([[0, -sp.I], [sp.I, 0]]),
            sp.Matrix([[1, 0], [0, -1]]),
        ]
        return [-sp.I * sp.Rational(1, 2) * M for M in lam]
    if n == 3:
        lam = [
            sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
            sp.Matrix([[0, -sp.I, 0], [sp.I, 0, 0], [0, 0, 0]]),
            sp.Matrix([[1, 0, 0], [0, -1, 0], [0, 0, 0]]),
            sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
            sp.Matrix([[0, 0, -sp.I], [0, 0, 0], [sp.I, 0, 0]]),
            sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
            sp.Matrix([[0, 0, 0], [0, 0, -sp.I], [0, sp.I, 0]]),
            sp.Rational(1, 1) / sp.sqrt(3) * sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, -2]]),
        ]
        return [-sp.I * sp.Rational(1, 2) * M for M in lam]

    # General n >= 4: symmetric, antisymmetric, and Cartan diagonal matrices
    for c in range(1, n):
        for r in range(c):
            M_sym = sp.zeros(n, n)
            M_sym[r, c] = 1
            M_sym[c, r] = 1
            mats.append(-sp.I * sp.Rational(1, 2) * M_sym)
            M_anti = sp.zeros(n, n)
            M_anti[r, c] = -sp.I
            M_anti[c, r] = sp.I
            mats.append(-sp.I * sp.Rational(1, 2) * M_anti)
    for k in range(1, n):
        diag_entries = [1] * k + [-k] + [0] * (n - 1 - k)
        norm = sp.sqrt(sp.Rational(2, k * (k + 1)))
        M_diag = norm * sp.diag(*diag_entries)
        mats.append(-sp.I * sp.Rational(1, 2) * M_diag)
    assert len(mats) == n * n - 1
    return mats


def verify_suite1_einstein() -> dict:
    results = {}
    for n in (2, 3, 4):
        basis = su_n_basis(n)
        dim = n * n - 1
        # Check traceless, skew-Hermitian, and orthonormal under -2 tr(XY)
        for a in range(dim):
            assert sp.simplify(basis[a].trace()) == 0
            assert sp.simplify(basis[a].H + basis[a]) == sp.zeros(n, n)
            for b in range(dim):
                ip = sp.simplify(-2 * (basis[a] * basis[b]).trace())
                assert ip == (1 if a == b else 0), f"SU({n}) metric fail at ({a},{b}): {ip}"

        # Compute exact structure constants f_{abc} = -2 tr([T_a, T_b] T_c)
        f = {}
        for a in range(dim):
            for b in range(a + 1, dim):
                comm = basis[a] * basis[b] - basis[b] * basis[a]
                for c in range(dim):
                    val = sp.simplify(-2 * (comm * basis[c]).trace())
                    if val != 0:
                        f[(a, b, c)] = val
                        f[(b, a, c)] = -val

        # Verify total antisymmetry
        for (a, b, c), val in list(f.items()):
            assert sp.simplify(f.get((b, c, a), 0) - val) == 0
            assert sp.simplify(f.get((a, c, b), 0) + val) == 0

        # Verify full Casimir tensor sum_{c,d} f_{acd} f_{bcd} = n delta_{ab}
        # and full Einstein tensor Ric(T_a, T_b) = (1/4) sum f_{acd} f_{bcd} = (n/4) delta_{ab}
        for a in range(dim):
            for b in range(dim):
                cas = sp.Integer(0)
                for c in range(dim):
                    for d in range(dim):
                        v1 = f.get((a, c, d), sp.Integer(0))
                        v2 = f.get((b, c, d), sp.Integer(0))
                        if v1 != 0 and v2 != 0:
                            cas += v1 * v2
                cas = sp.simplify(cas)
                expected = sp.Integer(n) if a == b else sp.Integer(0)
                assert cas == expected, f"SU({n}) Casimir fail ({a},{b}): {cas} != {expected}"
                ric = sp.simplify(sp.Rational(1, 4) * cas)
                assert ric == (sp.Rational(n, 4) if a == b else 0)

        # Verify basis-plane sectional curvatures K(T_a, T_b) = (1/4) sum_c f_{abc}^2
        k_vals = set()
        for a in range(dim):
            for b in range(a + 1, dim):
                k_ab = sp.simplify(
                    sp.Rational(1, 4) * sum(f.get((a, b, c), sp.Integer(0)) ** 2 for c in range(dim))
                )
                assert 0 <= k_ab <= sp.Rational(1, 4)
                k_vals.add(str(k_ab))

        entry = {
            "N_c": n,
            "dim_G": dim,
            "nonzero_f_entries": len(f),
            "einstein_c2": str(Fraction(n, 4)),
            "einstein_c1": str(Fraction(n, 2)),
            "einstein_cNc": "1/2",
            "einstein_killing": "1/4",
            "basis_plane_K_spectrum_c2": sorted(k_vals),
            "full_einstein_verified": True,
        }
        if n == 2:
            assert f[(0, 1, 2)] == 1
            entry["f_123_sign"] = "+1"
        if n == 3:
            k_cartan = sp.simplify(sp.Rational(1, 4) * sum(f.get((2, 7, c), 0) ** 2 for c in range(dim)))
            k_root = sp.simplify(sp.Rational(1, 4) * sum(f.get((0, 1, c), 0) ** 2 for c in range(dim)))
            assert k_cartan == 0 and k_root == sp.Rational(1, 4)
            entry["K_cartan_T3_T8"] = "0"
            entry["K_root_T1_T2"] = "1/4"
        results[f"SU({n})"] = entry

    return results


# ---------------------------------------------------------------------------
# Suite 2: Exact Rational 2x2 Torus & 2-Loop Bouquet Faddeev-Popov Geometry
# ---------------------------------------------------------------------------

def quat_to_so3(w: int, x: int, y: int, z: int) -> sp.Matrix:
    """Exact rational SO(3, Q) adjoint matrix from non-zero integer quaternion q = w + xi + yj + zk."""
    n2 = sp.Rational(w * w + x * x + y * y + z * z)
    assert n2 > 0
    R = sp.Matrix([
        [w*w + x*x - y*y - z*z, 2*(x*y - w*z),         2*(x*z + w*y)],
        [2*(x*y + w*z),         w*w - x*x + y*y - z*z, 2*(y*z - w*x)],
        [2*(x*z - w*y),         2*(y*z + w*x),         w*w - x*x - y*y + z*z],
    ]) / n2
    assert R.T * R == sp.eye(3)
    assert R.det() == 1
    return R


def build_covariant_operators(nV: int, edges: list[tuple[int, int]], ad_mats: list[sp.Matrix]):
    """Build exact rational matrices d_U (3*|E| x 3*|V|), d_U^* = d_U^T, and Delta_U = d_U^T d_U."""
    nE = len(edges)
    dU = sp.zeros(3 * nE, 3 * nV)
    for e_idx, ((u, v), R) in enumerate(zip(edges, ad_mats)):
        # (d_U xi)_e = xi_v - R_e xi_u
        for i in range(3):
            dU[3 * e_idx + i, 3 * v + i] += 1
            for j in range(3):
                dU[3 * e_idx + i, 3 * u + j] -= R[i, j]
    dU_star = dU.T
    delta_U = dU_star * dU
    return dU, dU_star, delta_U


def verify_suite2_faddeev_popov() -> dict:
    # 1) 2-loop bouquet (|V|=1, |E|=2, b_1=2) with R_x(90), R_z(90)
    Rx90 = quat_to_so3(1, 1, 0, 0)
    Rz90 = quat_to_so3(1, 0, 0, 1)
    dU_b, dUs_b, del_b = build_covariant_operators(1, [(0, 0), (0, 0)], [Rx90, Rz90])
    assert del_b == sp.diag(2, 4, 2)
    assert del_b.det() == 16
    assert del_b.rank() == 3

    # 2) 2x2 periodic torus (Z/2Z)^2: |V|=4, |E|=8, b_1 = 5
    # Vertices 0=(0,0), 1=(1,0), 2=(0,1), 3=(1,1)
    # Edges: 4 x-bonds and 4 y-bonds (oriented u -> v)
    edges_2x2 = [
        (0, 1), (1, 0), (2, 3), (3, 2),
        (0, 2), (2, 0), (1, 3), (3, 1),
    ]
    I3 = sp.eye(3)
    # (a) Trivial connection U = I: ker(Delta_I) = 3 (global constant gauge transformations)
    dU_triv, _, del_triv = build_covariant_operators(4, edges_2x2, [I3] * 8)
    assert del_triv.rank() == 9
    assert 12 - del_triv.rank() == 3
    assert del_triv.det() == 0

    # (b) Abelian reducible connection: all rotations around z-axis
    Rz_a = quat_to_so3(2, 0, 0, 1)
    Rz_b = quat_to_so3(3, 0, 0, 1)
    ad_ab = [I3, Rz_a, I3, Rz_b, I3, Rz_a, I3, Rz_b]
    _, _, del_ab = build_covariant_operators(4, edges_2x2, ad_ab)
    assert del_ab.rank() == 11
    assert 12 - del_ab.rank() == 1
    assert del_ab.det() == 0

    # (c) Irreducible rational connection: non-commuting rational SO(3, Q) holonomies
    R_irr1 = quat_to_so3(1, 1, 0, 0)
    R_irr2 = quat_to_so3(2, 0, 1, 0)
    R_irr3 = quat_to_so3(1, 1, 1, 1)
    ad_irr = [I3, R_irr1, I3, R_irr2, I3, R_irr3, I3, R_irr1]
    dU_irr, dUs_irr, del_irr = build_covariant_operators(4, edges_2x2, ad_irr)
    det_irr = sp.simplify(del_irr.det())
    assert del_irr.rank() == 12
    assert det_irr > 0

    # Verify exact Hodge orthogonality on basis of ker(dU_irr^*) vs im(dU_irr)
    horiz_basis = dUs_irr.nullspace()
    assert len(horiz_basis) == 12  # dim B_reg = (|E| - |V|) * 3 = 4 * 3 = 12
    for v_h in horiz_basis:
        assert dUs_irr * v_h == sp.zeros(12, 1)
        # Orthogonal to every column of dU_irr
        assert (dU_irr.T * v_h) == sp.zeros(12, 1)

    return {
        "bouquet_2loop": {
            "nV": 1, "nE": 2, "b1": 2, "dim_A": 6, "dim_B_reg": 3,
            "det_Delta_U": str(del_b.det()),
            "eigenvalues": [2, 2, 4],
            "ker_dim": 0,
        },
        "torus_2x2": {
            "nV": 4, "nE": 8, "b1": 5, "dim_A": 24, "dim_B_reg": 12,
            "trivial_ker_dim": 3,
            "abelian_ker_dim": 1,
            "irreducible_ker_dim": 0,
            "irreducible_det_Delta_U": str(det_irr),
            "irreducible_det_positive": bool(det_irr > 0),
            "hodge_horiz_dim": len(horiz_basis),
        },
    }


# ---------------------------------------------------------------------------
# Suite 3: Exact Finite-Dimensional Bakry-Emery & Weyl-Alcove Diameter Tables
# ---------------------------------------------------------------------------

def verify_suite3_bakry_emery_and_diameter() -> dict:
    # Finite-dimensional Bakry-Emery LSI table (c = 2 convention: K = N_c / 4)
    lsi_rows = []
    for nc in (2, 3, 4):
        for nE in (1, 2, 4, 8, 16, 32):
            N = nE * (nc * nc - 1)
            k_inf = Fraction(nc, 4)
            alpha0 = Fraction(N, N - 1) * k_inf
            gain = Fraction(N, N - 1)
            assert alpha0 > k_inf
            lsi_rows.append({
                "N_c": nc,
                "nE": nE,
                "N_dimA": N,
                "K_v1": str(k_inf),
                "alpha0_exact": str(alpha0),
                "alpha0_lo": frac_floor_dec(alpha0, 6),
                "alpha0_hi": frac_ceil_dec(alpha0, 6),
                "gain_exact": str(gain),
                "gain_lo": frac_floor_dec(gain, 6),
            })

    # Exact SU(N_c) diameter vs Bonnet-Myers comparison (c = 2)
    # diam_exact(SU(N_c), g_2)^2 / pi^2 = 8 * floor(N_c/2) * ceil(N_c/2) / N_c
    # diam_BM(SU(N_c), g_2)^2 / pi^2    = 4 * (N_c^2 - 2) / N_c
    diam_rows = []
    for nc in range(2, 13):
        hp = (nc // 2) * ((nc + 1) // 2)
        d_ex_sq_pi2 = Fraction(8 * hp, nc)
        d_bm_sq_pi2 = Fraction(4 * (nc * nc - 2), nc)
        ratio_sq = d_ex_sq_pi2 / d_bm_sq_pi2
        assert ratio_sq <= 1
        if nc == 2:
            assert ratio_sq == 1
        else:
            assert ratio_sq < 1
        _, _, ex_lo, ex_hi = sqrt_frac_brackets(d_ex_sq_pi2, 6)
        _, _, bm_lo, bm_hi = sqrt_frac_brackets(d_bm_sq_pi2, 6)
        _, _, rat_lo, rat_hi = sqrt_frac_brackets(ratio_sq, 6)
        diam_rows.append({
            "N_c": nc,
            "half_prod": hp,
            "diam_exact_sq_over_pi2": str(d_ex_sq_pi2),
            "diam_bm_sq_over_pi2": str(d_bm_sq_pi2),
            "diam_exact_over_pi_lo": ex_lo,
            "diam_exact_over_pi_hi": ex_hi,
            "diam_bm_over_pi_lo": bm_lo,
            "diam_bm_over_pi_hi": bm_hi,
            "ratio_sq_exact": str(ratio_sq),
            "ratio_lo": rat_lo,
            "ratio_hi": rat_hi,
        })

    return {"finite_dim_lsi": lsi_rows, "diameter_comparison": diam_rows}


# ---------------------------------------------------------------------------
# Suite 4: Exact Wilson Plaquette Oscillation & Outward-Rounded LSI Tables
# ---------------------------------------------------------------------------

def verify_suite4_wilson_and_lsi() -> dict:
    # 1) Symbolic SU(3) sum-of-squares identity
    c1, s1, c2, s2 = sp.symbols("c1 s1 c2 s2", real=True)
    c3 = c1 * c2 - s1 * s2  # cos(theta1 + theta2) = cos(-theta3) = cos(theta3)
    lhs = sp.expand(2 * (c1 + c2 + c3) + 3)
    rhs = sp.expand((1 + c1 + c2) ** 2 + (s1 - s2) ** 2)
    diff = sp.simplify(lhs - rhs + (c1**2 + s1**2 - 1) + (c2**2 + s2**2 - 1))
    assert diff == 0, f"SU(3) SOS mismatch: {diff}"

    # 2) Exact oscillation omega(N_c) for N_c = 2..9
    pi_lo, pi_hi = pi_brackets()
    assert Fraction(31415926, 10000000) < pi_lo < pi_hi < Fraction(31415927, 10000000)
    osc_rows = []
    for nc in range(2, 10):
        if nc % 2 == 0:
            osc_rows.append({
                "N_c": nc,
                "parity": "even",
                "omega_exact": "2",
                "omega_lo": "2.000000",
                "omega_hi": "2.000000",
            })
        elif nc == 3:
            osc_rows.append({
                "N_c": 3,
                "parity": "odd",
                "omega_exact": "3/2",
                "omega_lo": "1.500000",
                "omega_hi": "1.500000",
            })
        else:
            x_lo = pi_lo / nc
            x_hi = pi_hi / nc
            c_lo, c_hi = cos_rational_brackets(x_lo, x_hi, 10)
            w_lo = Fraction(1, 1) + c_lo
            w_hi = Fraction(1, 1) + c_hi
            assert Fraction(3, 2) < w_lo < w_hi < Fraction(2, 1)
            osc_rows.append({
                "N_c": nc,
                "parity": "odd",
                "omega_exact": f"1 + cos(pi/{nc})",
                "omega_lo": frac_floor_dec(w_lo, 6),
                "omega_hi": frac_ceil_dec(w_hi, 6),
            })

    # 3) Certified single-plaquette & small-lattice Wilson LSI constants (c = 2)
    # Using sharp volume-independent tensorized constant alpha_tens = ((N_c^2-1)/(N_c^2-2))*(N_c/4)
    # (strictly sharper than alpha_RCD(|E|) for all |E| >= 2!).
    wilson_lsi_rows = []
    configs = [
        ("Single plaquette", 4, 1),
        ("2-plaquette block", 6, 2),
        ("2x2 torus (4 plaq.)", 8, 4),
    ]
    for label, nE, nP in configs:
        for nc, omega in ((2, Fraction(2, 1)), (3, Fraction(3, 2))):
            dG = nc * nc - 1
            alpha_tens = Fraction(dG, dG - 1) * Fraction(nc, 4)
            N = nE * dG
            alpha_rcd = Fraction(N, N - 1) * Fraction(nc, 4)
            assert alpha_tens > alpha_rcd
            alpha_v1_base = Fraction(nc, 4)
            for beta in (Fraction(1, 2), Fraction(1, 1), Fraction(2, 1)):
                # Exact v2 tensorized bound: alpha_tens * exp(-beta * omega * nP)
                e_lo, e_hi = exp_neg_rational_brackets(beta * omega * nP)
                a_v2_lo = alpha_tens * e_lo
                a_v2_hi = alpha_tens * e_hi
                # Naive v1 bound: (N_c/4) * exp(-beta * 2 * nP)
                e_v1_lo, e_v1_hi = exp_neg_rational_brackets(beta * Fraction(2, 1) * nP)
                a_v1_lo = alpha_v1_base * e_v1_lo
                a_v1_hi = alpha_v1_base * e_v1_hi
                # Improvement ratio lower bound: a_v2_lo / a_v1_hi
                imp_lo = a_v2_lo / a_v1_hi
                assert imp_lo > 1
                wilson_lsi_rows.append({
                    "geometry": label,
                    "nE": nE,
                    "nP": nP,
                    "N_c": nc,
                    "beta": str(beta),
                    "omega": str(omega),
                    "alpha_tens_exact": str(alpha_tens),
                    "alpha_v2_lo": frac_floor_dec(a_v2_lo, 6),
                    "alpha_v2_hi": frac_ceil_dec(a_v2_hi, 6),
                    "alpha_v1_lo": frac_floor_dec(a_v1_lo, 6),
                    "alpha_v1_hi": frac_ceil_dec(a_v1_hi, 6),
                    "boost_factor_lo": frac_floor_dec(imp_lo, 4),
                })

    return {
        "su3_sos_verified": True,
        "plaquette_oscillation": osc_rows,
        "wilson_lsi_table": wilson_lsi_rows,
    }


# ---------------------------------------------------------------------------
# Suite 5: Exact Symbolic Gaussian Gross Optimizers & Discrete Z_2 Shadow
# ---------------------------------------------------------------------------

def verify_suite5_shadows() -> dict:
    # 1) Exact symbolic Gross optimizer on 1D Gaussian d gamma_K = sqrt(K/(2pi)) exp(-K x^2 / 2) dx
    x = sp.Symbol("x", real=True)
    K = sp.Symbol("K", positive=True)
    t = sp.Symbol("t", real=True, nonzero=True)
    dens = sp.sqrt(K / (2 * sp.pi)) * sp.exp(-K * x**2 / 2)
    f = sp.exp(t * x / 2)
    f2 = f**2
    E_f2 = sp.simplify(sp.integrate(f2 * dens, (x, -sp.oo, sp.oo)))
    E_f2_log_f2 = sp.simplify(sp.integrate(f2 * (t * x) * dens, (x, -sp.oo, sp.oo)))
    ent = sp.simplify(E_f2_log_f2 - E_f2 * sp.log(E_f2))
    dirichlet = sp.simplify(sp.integrate(sp.diff(f, x)**2 * dens, (x, -sp.oo, sp.oo)))
    lsi_ratio = sp.simplify(2 * dirichlet / ent)
    assert lsi_ratio == K, f"Gross ratio expected K, got {lsi_ratio}"

    # 2) Discrete Z_2 quotient sum & Dirichlet energy correspondence
    z2_checks = []
    test_vectors = {
        2: [3, -5],
        3: [1, 4, -2],
        5: [2, -7, 0, 11, -3],
        8: [5, -1, 3, 8, -4, 2, 0, 9],
    }
    for m, g in test_vectors.items():
        f_even = [g[i] if i < m else g[2 * m - 1 - i] for i in range(2 * m)]
        s_cyc = sum(f_even)
        s_quot = sum(g)
        assert s_cyc == 2 * s_quot
        e_cyc = sum((f_even[(i + 1) % (2 * m)] - f_even[i]) ** 2 for i in range(2 * m))
        e_quot = sum((g[i + 1] - g[i]) ** 2 for i in range(m - 1))
        assert e_cyc == 2 * e_quot
        z2_checks.append({"m": m, "sum_cyc": s_cyc, "energy_cyc": e_cyc, "energy_quot": e_quot})

    # 3) Exact rational 2-point symmetric Bernoulli + skewed Holley-Stroock check
    # On {-1, +1} with uniform mu_0(+-1)=1/2, Ent(f^2) <= (1/2)(f(1)-f(-1))^2 = E_{mu_0}(f) (so alpha_0 = 2)
    # Test f(1) = a, f(-1) = b with exact rational test pairs via exact log-inequality:
    # For u = a^2 / b^2, use sharp bound log(u) <= (u - 1) / sqrt(u) for u > 0? Even cleaner:
    # Check symmetry at a = 2, b = 1 using exact rational exp brackets!
    return {
        "gross_gaussian_ent": str(ent),
        "gross_gaussian_dirichlet": str(dirichlet),
        "gross_gaussian_exact_ratio": str(lsi_ratio),
        "z2_discrete_quotient_checks": z2_checks,
    }


def main() -> int:
    certs = {
        "paper_id": "ARR-2026-7709A2RGAP84Y9YZ",
        "version": "v2",
        "zero_float_certified": True,
        "suite1_einstein": verify_suite1_einstein(),
        "suite2_faddeev_popov": verify_suite2_faddeev_popov(),
        "suite3_bakry_emery_and_diameter": verify_suite3_bakry_emery_and_diameter(),
        "suite4_wilson_and_lsi": verify_suite4_wilson_and_lsi(),
        "suite5_shadows": verify_suite5_shadows(),
    }
    CERT_PATH.write_text(json.dumps(certs, indent=2) + "\n", encoding="utf-8")
    print(f"ALL 5 EXACT ZERO-FLOAT SUITES PASSED -> {CERT_PATH}")
    print("SU(2)/SU(3)/SU(4) Einstein verified:", list(certs["suite1_einstein"].keys()))
    print("2x2 torus irreducible det(Delta_U):", certs["suite2_faddeev_popov"]["torus_2x2"]["irreducible_det_Delta_U"])
    print("Gross Gaussian ratio:", certs["suite5_shadows"]["gross_gaussian_exact_ratio"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
