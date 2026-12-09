"""Zero-float pytest suite for ARR-2026-1A7WS4SDF0894BPS v2 (run with `pytest -W error`)."""
from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    assert ast_zero_float_audit.main() == 0


def test_suite_1_L2_rational_witness() -> None:
    res = exact_verify.suite_1_L2_rational_witness()
    assert res["eigenvalues"] == [1089, 528, 33, 16]
    assert res["specRatio"] == "16/33"
    assert res["c_sq"] == "36450/1073"
    assert res["ub_sq"] == "32/1073"
    assert len(res["steps"]) == 4


def test_suite_2_indefinite_witness() -> None:
    res = exact_verify.suite_2_indefinite_witness()
    assert res["rayleigh_on_perp"] == -2
    assert res["specGap"] == 2
    assert res["N0_alg"] == 2
    assert res["oscillation_steps"][1]["below_perron_term"] is True
    assert res["oscillation_steps"][2]["below_perron_term"] is False


def test_suite_3_symbolic_identities() -> None:
    res = exact_verify.suite_3_symbolic_identities()
    assert res["charpoly_at_odd1_strictly_negative"] is True
    assert res["connected_cov_shift_invariant"] is True


def test_suite_4_exact_coupled_tables() -> None:
    res = exact_verify.suite_4_exact_coupled_tables()
    ferro = res["ferro_ordered"]
    para = res["para_disordered"]
    assert ferro["phase"] == "ordered_ferromagnetic"
    assert para["phase"] == "disordered_paramagnetic"
    # Match v1's periodic L=2 ratio 0.920520 and L=4 ratio 0.996356
    assert ferro["periodic"][1]["specRatio_lo"].startswith("0.9205")
    assert ferro["periodic"][3]["specRatio_lo"].startswith("0.9963")
    assert para["periodic"][1]["specRatio_lo"].startswith("0.4664")
    assert para["periodic"][3]["specRatio_lo"].startswith("0.5937")


def test_suite_5_weak_and_strong_coupling_bounds() -> None:
    res = exact_verify.suite_5_weak_and_scaled_coupling_ostrowski()
    assert len(res["weak_fixed_open"]) == 3
    assert len(res["strong_coupling_L3_periodic"]) == 3


def test_suite_6_parity_dirichlet_and_sharpness() -> None:
    res = exact_verify.suite_6_parity_dirichlet_and_sharpness()
    assert res["rank1_Ku_zero"] is True
    assert Fraction(res["parity_dirichlet_lb"]) <= Fraction(16, 33)


def test_N0_boundary_weight_convention() -> None:
    """Explicitly verify N=0 path sum uses boundary weight w(x) ONCE."""
    J = exact_verify.build_z2_J(2, Fraction(7), Fraction(4))
    s = [Fraction(4), Fraction(1), Fraction(1), Fraction(4)]
    w = [si * si for si in s]
    A = [Fraction(2), Fraction(-3), Fraction(5), Fraction(7)]
    B = [Fraction(-1), Fraction(4), Fraction(2), Fraction(3)]
    bf0 = exact_verify.brute_force_path_sum(J, w, 0, A, B)
    direct0 = sum(A[x] * B[x] * w[x] for x in range(4))
    sA = [s[x] * A[x] for x in range(4)]
    sB = [s[x] * B[x] for x in range(4)]
    assert bf0 == direct0 == exact_verify.inner(sA, sB)
