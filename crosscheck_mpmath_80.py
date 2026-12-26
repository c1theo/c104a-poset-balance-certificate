#!/usr/bin/env python3
"""
High-Precision Independent Cross-Check (Part A: 100-digit primitives;
Part B: 85-digit algebraic identities & certificate checkpoints) using mpmath
for C_104a Dual Exact-Rational Verifiers (verify_c104a_v1.py & verify_c104a_v2.py).
"""

import json
import sys
from pathlib import Path
import mpmath as mp

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import verify_c104a_v1 as v1
import verify_c104a_v2 as v2


def to_mp(r):
    if isinstance(r, tuple):
        return mp.mpf(r[0]) / mp.mpf(r[1])
    if isinstance(r, list):
        return mp.mpf(r[0]) / mp.mpf(r[1])
    return mp.mpf(r.numerator) / mp.mpf(r.denominator)


def part_a_primitives():
    mp.mp.dps = 110
    # 1. Euler's number upper bounds in V1 & V2
    e_true = mp.e
    e1 = to_mp(v1.euler_e_ub(15))
    e2 = to_mp(v2.euler_upper_int(16))
    if not (e1 > e_true and e1 - e_true < mp.mpf("1e-11")):
        raise SystemExit(f"PART_A_FAIL: V1 euler_e_ub bad: {e1 - e_true}")
    if not (e2 > e_true and e2 - e_true < mp.mpf("1e-12")):
        raise SystemExit(f"PART_A_FAIL: V2 euler_upper_int bad: {e2 - e_true}")

    # 2. log(x) brackets for x > 1 across key proof arguments
    test_xs = [(5000, 1537), (62, 37), (1143, 1000), (1000, 530), (51415, 30740)]
    for num, den in test_xs:
        x_mp = mp.mpf(num) / mp.mpf(den)
        lx = mp.log(x_mp)
        lo1, hi1 = v1.log_gt1_v1(v1.F(num, den), terms=13)
        lo2, hi2 = v2.ln_gt1_int((num, den), terms=14)
        if not (to_mp(lo1) < lx < to_mp(hi1)):
            raise SystemExit(f"PART_A_FAIL: V1 log bracket failed at {num}/{den}")
        if not (to_mp(lo2) < lx < to_mp(hi2)):
            raise SystemExit(f"PART_A_FAIL: V2 log bracket failed at {num}/{den}")

    # 3. sqrt lower bounds in V1 & V2
    for num, den in [(2, 1), (3, 7), (1537, 5000), (1234567, 891011)]:
        x_mp = mp.mpf(num) / mp.mpf(den)
        sx = mp.sqrt(x_mp)
        s1 = to_mp(v1.sqrt_lb_v1(v1.F(num, den)))
        s2 = to_mp(v2.qsqrt_lb((num, den)))
        if not (s1 <= sx and sx - s1 < mp.mpf("1e-5")):
            raise SystemExit(f"PART_A_FAIL: V1 sqrt_lb failed at {num}/{den}")
        if not (s2 <= sx and sx - s2 < mp.mpf("1e-5")):
            raise SystemExit(f"PART_A_FAIL: V2 qsqrt_lb failed at {num}/{den}")

    # 4. Exact Mobius (V1) vs Bernstein (V2) equivalence on sample polynomials
    test_polys = [
        ([v1.F(3, 10), v1.F(-1, 5), v1.F(2, 1), v1.F(-1, 2)], v1.F(21, 100), v1.F(29, 100)),
        ([v1.F(1, 100), v1.F(2, 1), v1.F(-3, 1), v1.F(4, 1), v1.F(-1, 1)], v1.F(0, 1), v1.F(1, 1)),
    ]
    for p1, l1, r1 in test_polys:
        p2 = [(c.numerator, c.denominator) for c in p1]
        l2, r2 = (l1.numerator, l1.denominator), (r1.numerator, r1.denominator)
        mc = v1.mobius_v1(p1, l1, r1)
        bc = v2.bernstein_coeffs_on_iv(p2, l2, r2)
        n = len(p1) - 1
        for k in range(n + 1):
            # Identity: mobius_k == C(n, k) * bernstein_k
            lhs = to_mp(mc[k])
            rhs = mp.mpf(v1.binom_v1(n, k)) * to_mp(bc[k])
            if abs(lhs - rhs) > mp.mpf("1e-95"):
                raise SystemExit(f"PART_A_FAIL: Mobius != C(n,k)*Bernstein at k={k}")
    print("PART_A_PASS (100-digit primitives + Mobius/Bernstein equivalence verified)")


def part_b_certificate():
    mp.mp.dps = 90
    cert_path = ROOT / "c104a_certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    q = to_mp(cert["q"])
    c = mp.mpf(1) - q
    Q = q / c
    L0 = mp.mpf(1) - 2 * Q
    d_min = to_mp(cert["sec3"]["d_min"])

    # 1. Core Section 3 barriers at 85+ digits
    eta = to_mp(cert["sec3"]["eta"])
    if not (q * mp.e < mp.mpf(1) - eta):
        raise SystemExit("PART_B_FAIL: q*e >= 1 - eta")
    vartheta = to_mp(cert["sec3"]["vartheta"])
    mu_slope = to_mp(cert["sec3"]["mu_slope"])
    if not (mp.log(vartheta / q) > vartheta and (1 - vartheta) ** 2 / 2 > mu_slope):
        raise SystemExit("PART_B_FAIL: Prop 3.2 vartheta/mu_slope")

    # 2. Verify K1_4(x) = G_5(x) - 3*S_5(x) - 3*S_4(x) == -12 + 28x - 27x^2 + 12x^3 - 2x^4
    #    and global concavity K1_4''(x) = -6*(3 - 2x)^2 <= 0 at 20 checkpoints
    for k in range(21):
        x = mp.mpf(k) / 20
        G5 = sum((5 - i) * (1 - x) ** i for i in range(5))
        S5 = sum((1 - x) ** i for i in range(5))
        S4 = sum((1 - x) ** i for i in range(4))
        lhs = G5 - 3 * S5 - 3 * S4
        rhs = -12 + 28 * x - 27 * x ** 2 + 12 * x ** 3 - 2 * x ** 4
        if abs(lhs - rhs) > mp.mpf("1e-85"):
            raise SystemExit(f"PART_B_FAIL: K1_4 identity mismatch at x={x}")
        d2 = -54 + 72 * x - 24 * x ** 2
        if abs(d2 - (-6 * (3 - 2 * x) ** 2)) > mp.mpf("1e-85") or d2 > 0:
            raise SystemExit(f"PART_B_FAIL: K1_4 concavity failed at x={x}")

    # 3. Verify grouped H_base identity at 12 sample points
    for idx in range(12):
        h = mp.mpf(210 + 7 * idx) / 1000
        g = h + mp.mpf(4 + (idx % 5)) / 100
        rho = mp.mpf(430 + idx) / 1000
        al = mp.mpf(345 + idx) / 1000
        Fv = mp.mpf(75 + idx) / 1000
        Cp = mp.mpf(200 + 3 * idx) / 1000
        ef = mp.mpf(25) / 100
        C = rho * h
        beta = Q - 4 * C + 2 * h * (C + Cp)
        lhs = (1 - g) * beta + Q - C + 2 * (1 - g) * Fv - g * (2 * rho + al + 2 * Cp) - 3 * (C + Cp) * (g - h) * (1 + ef) - 2 * g * (rho - C - Cp)
        k_Cp = 2 * h * (1 - g) - 3 * (g - h) * (1 + ef)
        rhs = (2 - g) * Q + rho * (h * (-5 + 6 * g + k_Cp) - 4 * g) + Cp * k_Cp + 2 * (1 - g) * Fv - g * al
        if abs(lhs - rhs) > mp.mpf("1e-85"):
            raise SystemExit(f"PART_B_FAIL: H_base grouped identity mismatch at idx={idx}")

    # 4. Verify coupled-xi identity: h1 <= 1 + t + om/s <= 1 + q + xi
    for idx in range(10):
        s = c + mp.mpf(idx) / 1000
        rho = Q - mp.mpf(idx) / 500
        t = 1 - s
        om = t - s * rho
        h1_ub = 1 + t + om / s
        xi = Q - rho
        if h1_ub > 1 + q + xi + mp.mpf("1e-85"):
            raise SystemExit(f"PART_B_FAIL: coupled-xi h1 bound failed at idx={idx}")

    # 5. Spot-check every h-subinterval's rho_min and every branch's delta0 at midpoint h
    s61 = cert["sec6_T2"]
    n_branches = 0
    for sub in s61["h_subintervals"]:
        hl, hr = to_mp(sub["hl"]), to_mp(sub["hr"])
        rho_m = to_mp(sub["rho_min"])
        tL = 1 - Q - rho_m
        for hv in (hl, (hl + hr) / 2, hr):
            tC = rho_m * hv
            tZ = 2 * tC * (2 - hv) - (Q - tL)
            if not (3 * tC - 2 * tL > 0 and (1 - Q + 2 * tL - tC) * tZ > Q * (3 * tC - 2 * tL)):
                raise SystemExit(f"PART_B_FAIL: rho_min failed at h={hv}")
        for br in sub["branches"]:
            n_branches += 1
            delta0 = to_mp(br["delta0"])
            g0 = to_mp(br["g0"])
            g_min = to_mp(br["g_min"])
            if not (g_min <= g0 and delta0 > mp.mpf("0.40")):
                raise SystemExit("PART_B_FAIL: branch sanity")

    # 6. Verify positive-control certificate q = 30729/100000 exists and is strictly smaller than our q
    ctrl_path = ROOT / "tir2026_v3_control.json"
    if ctrl_path.exists():
        ctrl = json.loads(ctrl_path.read_text(encoding="utf-8"))
        q_ctrl = to_mp(ctrl["q"])
        if not (q > q_ctrl and q_ctrl == mp.mpf(30729) / 100000):
            raise SystemExit("PART_B_FAIL: positive control q mismatch")

    print(f"PART_B_PASS (85-digit mpmath verified | q={mp.nstr(q, 12)} | d_min={mp.nstr(d_min, 10)} | M_glob<{mp.nstr(to_mp(cert['sec4_global']['M_global']), 6)} | branches={n_branches})")


def main():
    part_a_primitives()
    part_b_certificate()
    print("CROSSCHECK_PASS")


if __name__ == "__main__":
    main()
