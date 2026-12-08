"""Zero-float pytest suite for ARR-2026-7709A2RGAP84Y9YZ v2."""
from __future__ import annotations

from fractions import Fraction
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit_passes() -> None:
    assert ast_zero_float_audit.main() == 0


def test_suite1_einstein_su2_su3_su4() -> None:
    res = exact_verify.verify_suite1_einstein()
    assert res["SU(2)"]["einstein_c2"] == "1/2"
    assert res["SU(2)"]["f_123_sign"] == "+1"
    assert res["SU(2)"]["basis_plane_K_spectrum_c2"] == ["1/4"]
    assert res["SU(3)"]["einstein_c2"] == "3/4"
    assert res["SU(3)"]["K_cartan_T3_T8"] == "0"
    assert res["SU(3)"]["K_root_T1_T2"] == "1/4"
    assert res["SU(4)"]["einstein_c2"] == "1"
    assert res["SU(4)"]["dim_G"] == 15


def test_suite2_faddeev_popov_bouquet_and_torus() -> None:
    res = exact_verify.verify_suite2_faddeev_popov()
    assert res["bouquet_2loop"]["det_Delta_U"] == "16"
    assert res["bouquet_2loop"]["ker_dim"] == 0
    t = res["torus_2x2"]
    assert t["trivial_ker_dim"] == 3
    assert t["abelian_ker_dim"] == 1
    assert t["irreducible_ker_dim"] == 0
    assert t["irreducible_det_positive"] is True
    assert t["hodge_horiz_dim"] == 12


def test_suite3_bakry_emery_and_diameter_bounds() -> None:
    res = exact_verify.verify_suite3_bakry_emery_and_diameter()
    lsi = res["finite_dim_lsi"]
    # Single bond SU(2): N=3, alpha0 = (3/2)*(1/2) = 3/4
    row_su2_1 = [r for r in lsi if r["N_c"] == 2 and r["nE"] == 1][0]
    assert row_su2_1["alpha0_exact"] == "3/4"
    # Single bond SU(3): N=8, alpha0 = (8/7)*(3/4) = 6/7
    row_su3_1 = [r for r in lsi if r["N_c"] == 3 and r["nE"] == 1][0]
    assert row_su3_1["alpha0_exact"] == "6/7"
    # Diameter exact equality at N_c = 2, strict inequality for N_c >= 3
    diams = {r["N_c"]: r for r in res["diameter_comparison"]}
    assert diams[2]["ratio_sq_exact"] == "1"
    assert diams[3]["diam_exact_sq_over_pi2"] == "16/3"
    assert diams[3]["ratio_sq_exact"] == "4/7"
    assert diams[4]["diam_exact_sq_over_pi2"] == "8"
    assert diams[4]["ratio_sq_exact"] == "4/7"


def test_suite4_wilson_sos_and_lsi_sharpening() -> None:
    res = exact_verify.verify_suite4_wilson_and_lsi()
    assert res["su3_sos_verified"] is True
    osc = {r["N_c"]: r for r in res["plaquette_oscillation"]}
    assert osc[2]["omega_exact"] == "2"
    assert osc[3]["omega_exact"] == "3/2"
    # Check SU(3) boost factor strictly > 1 across all rows
    for row in res["wilson_lsi_table"]:
        assert Fraction(row["boost_factor_lo"]) > Fraction(1, 1)


def test_suite5_gross_gaussian_and_z2_quotient() -> None:
    res = exact_verify.verify_suite5_shadows()
    assert res["gross_gaussian_exact_ratio"] == "K"
    assert len(res["z2_discrete_quotient_checks"]) == 4


def test_outward_rounding_direction_guarantees() -> None:
    # Verify frac_floor_dec <= exact <= frac_ceil_dec on non-terminating rationals
    for num, den in [(1, 3), (6, 7), (22, 7), (16, 3), (3, 14)]:
        q = Fraction(num, den)
        lo = Fraction(exact_verify.frac_floor_dec(q, 6))
        hi = Fraction(exact_verify.frac_ceil_dec(q, 6))
        assert lo <= q <= hi
        assert hi - lo <= Fraction(1, 1000000)
