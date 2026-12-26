#!/usr/bin/env python3
"""
Hostile Negative-Control Test Suite (28 independent planted-error attacks)
for C_104a Dual Exact-Rational Verifiers (verify_c104a_v1.py & verify_c104a_v2.py).

Every single mutated certificate or hostile call MUST be rejected (non-zero exit code)
by BOTH V1 and V2 running under strict isolation: python -B -O -I -S.
"""

from concurrent.futures import ProcessPoolExecutor
import copy
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT_PATH = ROOT / "c104a_certificate.json"
V1_SCRIPT = ROOT / "verify_c104a_v1.py"
V2_SCRIPT = ROOT / "verify_c104a_v2.py"


def build_mutations(base):
    muts = []

    def add(name, fn):
        c = copy.deepcopy(base)
        fn(c)
        muts.append((name, c))

    # 1. Bad schema tag
    add("NC01_bad_schema", lambda c: c.__setitem__("schema", "wrong-schema"))
    # 2. Float literal smuggled in rational pair
    add("NC02_float_in_q", lambda c: c.__setitem__("q", [0.30736, 1]))
    # 3. Zero denominator in rational pair
    add("NC03_zero_den", lambda c: c["sec3"].__setitem__("eta", [1, 0]))
    # 4. Negative denominator in rational pair
    add("NC04_neg_den", lambda c: c["sec3"].__setitem__("eta", [-1, -10]))
    # 5. Bool smuggled as int in K3
    add("NC05_bool_as_K3", lambda c: c["sec6_T2"]["h_subintervals"][0]["branches"][0].__setitem__("K3", True))
    # 6. Inflate q past e-barrier (q*e >= 1 - eta)
    add("NC06_sec3_q_past_e_barrier", lambda c: c.__setitem__("q", [31, 100]))
    # 7. Overclaim d_min > 5/2 - 11/2*q
    add("NC07_sec3_d_min_too_large", lambda c: c["sec3"].__setitem__("d_min", [82, 100]))
    # 8. Overclaim mu_slope > (1 - vartheta)^2 / 2
    add("NC08_sec3_mu_slope_too_large", lambda c: c["sec3"].__setitem__("mu_slope", [125, 1000]))
    # 9. Tamper global bounded w-line intercept U0_g too small
    add("NC09_sec3_U0_g_too_small", lambda c: c["sec3"].__setitem__("U0_g", [135, 100]))
    # 10. Tamper global bounded C-line intercept c0_g too small
    add("NC10_sec3_c0_g_too_small", lambda c: c["sec3"].__setitem__("c0_g", [20, 100]))
    # 11. Tamper monotone grid U_ub below true value
    add("NC11_sec3_grid_U_too_small", lambda c: c["sec3"]["grid_rows"][15].__setitem__(1, [180, 100]))
    # 12. Tamper monotone grid C_ub below true value
    add("NC12_sec3_grid_C_too_small", lambda c: c["sec3"]["grid_rows"][20].__setitem__(2, [35, 100]))
    # 13. Non-increasing grid e_hi
    add("NC13_sec3_grid_non_monotone", lambda c: c["sec3"]["grid_rows"][10].__setitem__(0, [5, 100]))
    # 14. Overclaim impossibly small M_global = 0.680
    add("NC14_sec4g_M_global_too_small", lambda c: c["sec4_global"].__setitem__("M_global", [68, 100]))
    # 15. Gap in B_pieces contiguity
    add("NC15_sec4g_B_pieces_gap", lambda c: c["sec4_global"]["B_pieces"][0].__setitem__(1, [5, 100]))
    # 16. Sabotage Sec 5 with c_H too large
    add("NC16_sec5_c_H_too_large", lambda c: c["sec5"].__setitem__("c_H", [70, 100]))
    # 17. Sabotage Sec 6.2 with invalid u_max violating Lemma 6.4
    add("NC17_sec62_u_max_too_large", lambda c: c["sec6_l5"].__setitem__("u_max", [75, 100]))
    # 18. Sabotage Sec 7 with C0_lat too large
    add("NC18_sec7_C0_lat_too_large", lambda c: c["sec7"].__setitem__("C0_lat", [70, 100]))
    # 19. Gap in h_subintervals contiguity
    add("NC19_sec61_h_gap", lambda c: c["sec6_T2"]["h_subintervals"][0].__setitem__("hr", [215, 1000]))
    # 20. False rho_min too large on subinterval 0
    add("NC20_sec61_rho_min_too_large", lambda c: c["sec6_T2"]["h_subintervals"][0].__setitem__("rho_min", [46, 100]))
    # 21. Illegal K3=4 on a0 branch (where a < a0 can occur!)
    add("NC21_sec61_K3_4_on_a0_branch", lambda c: c["sec6_T2"]["h_subintervals"][0]["branches"][0].__setitem__("K3", 4))
    # 22. Inflate delta0 past B(a) on explicit K3=4 branch
    def m22(c):
        br = c["sec6_T2"]["h_subintervals"][0]["branches"][-1]
        br["delta0"] = [55, 100]
    add("NC22_sec61_delta0_too_large", m22)
    # 23. Underclaim g0 below true g(a_hi) on explicit K3=4 branch
    def m23(c):
        br = c["sec6_T2"]["h_subintervals"][0]["branches"][-1]
        br["g0"] = [25, 100]
    add("NC23_sec61_g0_too_small", m23)
    # 24. Overclaim g_min above certified rho_min*hl*a_lo/(al_hi_b - a_lo*L0)
    def m24(c):
        br = c["sec6_T2"]["h_subintervals"][0]["branches"][-1]
        br["g_min"] = [26, 100]
    add("NC24_sec61_g_min_too_large", m24)
    # 25. Overclaim x_min beyond contrapositive w(d_min + x_min) < 3 + delta0 - q
    def m25(c):
        br = c["sec6_T2"]["h_subintervals"][0]["branches"][-1]
        br["x_min"] = [22, 100]
    add("NC25_sec61_x_min_too_large", m25)
    # 26. Tamper B0 too low in x_segments[0] of explicit K3=4 branch
    def m26(c):
        br = c["sec6_T2"]["h_subintervals"][0]["branches"][-1]
        br["x_segments"][0][3] = [-8, 100]
    add("NC26_sec61_B0_too_low", m26)
    # 27. Out-of-range ks > 15 on branch 0
    def m27(c):
        br = c["sec6_T2"]["h_subintervals"][0]["branches"][0]
        br["ks"] = [16, 1]
    add("NC27_sec61_ks_out_of_range", m27)

    return muts


def run_verifier(script, cert_file):
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-I", "-S", str(script), str(cert_file)],
        capture_output=True,
        text=True,
        timeout=300,
    )
    return proc.returncode


def check_one(item):
    name, cert_str = item
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tf:
        tf.write(cert_str)
        p = Path(tf.name)
    try:
        rc1 = run_verifier(V1_SCRIPT, p)
        rc2 = run_verifier(V2_SCRIPT, p)
        return (name, rc1, rc2)
    finally:
        try:
            p.unlink()
        except OSError:
            pass


def check_nc28_neg_b0_s_1_over_1pQ():
    """
    Surgical negative control NC28: constructs a feasible negative-B0 box where
    H_new < 0 and R < 0 with B0 = -3/5 strictly between H_new/(1 + rho) and
    H_new/(1 + Q). A verifier that only checks H_new - (1 + rho)*R < 0 would
    falsely pass; BOTH V1 and V2 MUST reject B0 = -3/5 (and accept valid B0 = -11/20)
    under strict isolation python -B -O -I -S.
    """
    code_v1 = (
        "import sys; sys.path.insert(0, " + repr(str(ROOT)) + "); "
        "from fractions import Fraction as F; import verify_c104a_v1 as v1; "
        "a = (F(1921,4329), F(1,10), F(1,10), F(2,5), F(2,5), F(2,1), F(2,1), "
        "F(1,10), F(1,10), F(0,1), F(1,1), F(0,1), F(3,10), F(1,2), F(0,1)); "
        "v1.verify_B0_box_v1(*(a + (F(-11,20), F(0,1), 'valid_box'))); "
        "print('SANITY_OK'); "
        "v1.verify_B0_box_v1(*(a + (F(-3,5), F(0,1), 'hostile_box')))"
    )
    code_v2 = (
        "import sys; sys.path.insert(0, " + repr(str(ROOT)) + "); "
        "import verify_c104a_v2 as v2; "
        "a = ((1921,4329), (1,10), (1,10), (2,5), (2,5), (2,1), (2,1), "
        "(1,10), (1,10), (0,1), (1,1), (0,1), (3,10), (1,2), (0,1)); "
        "v2.cert_B0_box_z(*(a + ((-11,20), (0,1), 'valid_box'))); "
        "print('SANITY_OK'); "
        "v2.cert_B0_box_z(*(a + ((-3,5), (0,1), 'hostile_box')))"
    )
    p1 = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", "-c", code_v1], capture_output=True, text=True, timeout=60)
    p2 = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", "-c", code_v2], capture_output=True, text=True, timeout=60)
    if "SANITY_OK" not in p1.stdout or "SANITY_OK" not in p2.stdout:
        raise SystemExit(f"NC28_SANITY_FAILED: valid B0=-11/20 did not pass! p1={p1.stderr} p2={p2.stderr}")
    if p1.returncode == 0 or p2.returncode == 0:
        raise SystemExit(f"NEGATIVE_CONTROL_FAILED NC28_sec61_B0_neg_s_eq_1_over_1pQ: rc1={p1.returncode}, rc2={p2.returncode}")
    print("  [REJECTED BY V1 & V2] NC28_sec61_B0_neg_s_eq_1_over_1pQ", flush=True)


def main():
    base = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    muts = build_mutations(base)
    payloads = [(name, json.dumps(mutated)) for name, mutated in muts]
    passed = 0
    with ProcessPoolExecutor(max_workers=6) as ex:
        for name, rc1, rc2 in ex.map(check_one, payloads):
            if rc1 == 0 or rc2 == 0:
                raise SystemExit(f"NEGATIVE_CONTROL_FAILED {name}: rc1={rc1}, rc2={rc2}")
            passed += 1
            print(f"  [REJECTED BY V1 & V2] {name}", flush=True)
    check_nc28_neg_b0_s_1_over_1pQ()
    passed += 1
    total = len(muts) + 1
    print(f"ALL_NEGATIVE_CONTROLS_REJECTED: {passed}/{total}")


if __name__ == "__main__":
    main()
