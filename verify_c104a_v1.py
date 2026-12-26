#!/usr/bin/env python3
"""
Independent Verifier V1 (fractions.Fraction, zero-float, zero-ast.Div, zero-assert)
for the exact rational lower bound on constant 104a (balance constant of finite posets,
the 1/3-2/3 conjecture).

Runs strictly under: python -B -O -I -S verify_c104a_v1.py [certificate.json]
"""

import json
import sys
import time
from fractions import Fraction

F = Fraction
Z0 = F(0, 1)
Z1 = F(1, 1)
Z2 = F(2, 1)


class V1Rejection(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise V1Rejection(msg)


def fdiv(a, b):
    req(b.numerator != 0, "division by zero")
    return F(a.numerator * b.denominator, a.denominator * b.numerator)


def parse_rat(obj, label):
    req(isinstance(obj, list) and len(obj) == 2, f"{label}: expected [num, den]")
    n, d = obj[0], obj[1]
    req(
        isinstance(n, int) and not isinstance(n, bool)
        and isinstance(d, int) and not isinstance(d, bool)
        and d > 0,
        f"{label}: invalid rational {obj}",
    )
    return F(n, d)


def parse_int(obj, label):
    req(isinstance(obj, int) and not isinstance(obj, bool), f"{label}: expected int")
    return obj


def isqrt_v1(n):
    req(n >= 0, "negative isqrt")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def sqrt_lb_v1(x, scale=1000000):
    req(x > Z0, "sqrt_lb requires x > 0")
    k = isqrt_v1((x.numerator * scale * scale) // x.denominator)
    s = F(k, scale)
    req(s * s <= x and s > Z0, "sqrt_lb check failed")
    return s


def euler_e_ub(terms=15):
    s = Z0
    fact = 1
    for k in range(terms):
        if k > 0:
            fact *= k
        s += F(1, fact)
    fact_last = fact * terms
    rem = F(terms, fact_last * (terms - 1))
    return s + rem


def log_gt1_v1(x, terms=13):
    req(x > Z1, "log_gt1 requires x > 1")
    z = fdiv(x - Z1, x + Z1)
    z2 = z * z
    s = Z0
    zp = z
    for k in range(terms):
        s += fdiv(zp, F(2 * k + 1, 1))
        zp *= z2
    lo = Z2 * s
    hi = lo + fdiv(Z2 * zp, F(2 * terms + 1, 1) * (Z1 - z2))
    return lo, hi


def p_add(a, b):
    n = max(len(a), len(b))
    out = [Z0] * n
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    while len(out) > 1 and out[-1] == Z0:
        out.pop()
    return out


def p_sub(a, b):
    return p_add(a, [-v for v in b])


def p_mul(a, b):
    out = [Z0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u == Z0:
            continue
        for j, v in enumerate(b):
            out[i + j] += u * v
    while len(out) > 1 and out[-1] == Z0:
        out.pop()
    return out


def p_scale(a, s):
    return [v * s for v in a]


def p_eval(a, x):
    acc = Z0
    for c in reversed(a):
        acc = acc * x + c
    return acc


def binom_v1(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(k):
        num *= n - i
        den *= i + 1
    return num // den


def mobius_v1(poly, l, r, deg=None):
    n = (len(poly) - 1) if deg is None else deg
    req(n >= len(poly) - 1, "mobius deg too small")
    out = [Z0] * (n + 1)
    for i, pi in enumerate(poly):
        if pi == Z0:
            continue
        p1 = [F(binom_v1(i, j), 1) * (l ** (i - j)) * (r ** j) for j in range(i + 1)]
        m = n - i
        p2 = [F(binom_v1(m, j), 1) for j in range(m + 1)]
        prod = p_mul(p1, p2)
        for k, v in enumerate(prod):
            out[k] += pi * v
    return out


def check_poly_pos(poly, l, r, msg):
    req(l <= r, f"{msg}: inverted interval")
    if l == r:
        req(p_eval(poly, l) > Z0, f"{msg}: point eval <= 0")
        return
    cs = mobius_v1(poly, l, r)
    req(min(cs) > Z0, f"{msg}: min Mobius coeff = {min(cs)} <= 0 on [{l}, {r}]")


def check_quad_pos_all(A, B, C, msg):
    req(A > Z0, f"{msg}: A <= 0")
    req(B * B - F(4, 1) * A * C < Z0, f"{msg}: disc >= 0")


def check_quad_pos_iv(poly, l, r, msg):
    C, B, A = poly[0], poly[1], poly[2]
    req(A > Z0, f"{msg}: A <= 0")
    req(p_eval(poly, l) > Z0 and p_eval(poly, r) > Z0, f"{msg}: endpoint <= 0")
    xv = fdiv(-B, Z2 * A)
    if l < xv < r:
        req(B * B - F(4, 1) * A * C < Z0, f"{msg}: vertex <= 0")


# Exact rational interval arithmetic (zero float, zero ast.Div)
def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def iv_div(a, b):
    req(b[0] > Z0, "iv_div requires positive denominator")
    return iv_mul(a, (fdiv(Z1, b[1]), fdiv(Z1, b[0])))


def iv_pos(a):
    return (max(Z0, a[0]), max(Z0, a[1]))


def ck_v1(q, k, ell):
    R = Z1 + fdiv(Z1, ell)
    return q * ell - Z1 + q + fdiv(F(k, 1) * q, ell) - F(k, 1) + q * ell * (R ** k)


def hk_v1(q, k, ell):
    return ck_v1(q, k, ell) - q * ell + fdiv(F(k - 1, 1) * q, ell * ell)


def lj_v1(q, j, ell):
    return F(j, 1) - q * ell * ((Z1 + fdiv(Z1, ell)) ** j)


def l0_v1(q, ell):
    return F(5, 2) - q * (ell + F(5, 2) + fdiv(Z2, ell))


def d_lb_interval(q, ea, eb, d_min):
    d_lo = max(min(lj_v1(q, k, ea), lj_v1(q, k, eb)) for k in range(2, 15))
    if eb <= Z2:
        d_lo = max(d_lo, min(l0_v1(q, ea), l0_v1(q, eb)))
    return max(d_lo, d_min)


_W_CACHE_V1 = {}


def verify_w_upper_at_d(q, d_min, d_val, w_ub, tag):
    """Certify w(d) <= w_ub for all d <= d_val and all compatible ell >= 1."""
    c = Z1 - q
    ckey = (q, d_min)
    cached = _W_CACHE_V1.get(ckey)
    if cached is None or cached[0] < d_val:
        d_cap = max(d_val, d_min + F(35, 100))
        ell_max = Z1
        while max(lj_v1(q, k, ell_max) for k in range(2, 16)) <= d_cap:
            ell_max += F(1, 10)
        req(max(lj_v1(q, k, ell_max) for k in range(2, 16)) > d_cap, f"{tag}: ell_max")
        grid = [F(100 + 2 * k, 100) for k in range(51)]  # 1.00 .. 2.00 step 0.02
        cur = Z2
        while cur < ell_max:
            step_e = F(1, 100) if cur < F(3, 1) else F(1, 25)
            cur += step_e
            grid.append(min(cur, ell_max))
        etas = [
            F(11, 100), F(12, 100), F(13, 100), F(14, 100), F(15, 100), F(16, 100),
            F(18, 100), F(20, 100), F(23, 100), F(27, 100), F(32, 100), F(38, 100),
        ]
        rows = []
        for i in range(len(grid) - 1):
            ea, eb = grid[i], grid[i + 1]
            d_lo = d_lb_interval(q, ea, eb, d_min)
            best_ic = {}
            if eb <= Z2:
                for eta in etas:
                    theta = Z1 - eta
                    for iv in range(0, 11):
                        v = F(iv, 20)
                        chi = F(5, 2) - v
                        c_coeff = fdiv((F(1, 2) - v) + fdiv(v * v, Z2), Z2)
                        p_a = ea + Z2 + fdiv(Z1, ea) + (F(1, 2) - v) * (Z1 + fdiv(Z1, ea)) - eta
                        p_b = eb + Z2 + fdiv(Z1, eb) + (F(1, 2) - v) * (Z1 + fdiv(Z1, eb)) - eta
                        if p_a < c_coeff or p_b < c_coeff:
                            continue
                        num_hi = max(q * p_a + c * c_coeff, q * p_b + c * c_coeff)
                        a_lb = chi - fdiv(eta, Z2) - fdiv(num_hi, theta)
                        ic = fdiv(-a_lb, eta)
                        if eta not in best_ic or ic < best_ic[eta]:
                            best_ic[eta] = ic
            Ra = Z1 + fdiv(Z1, ea)
            Rb = Z1 + fdiv(Z1, eb)
            for j in range(2, 11):
                Rja, Rjb = Ra ** j, Rb ** j
                t1 = max(ea * Rja, eb * Rjb)
                t3a = fdiv(Rja, ea + Z1)
                t3b = fdiv(Rjb, eb + Z1)
                for iv in range(0, 11):
                    v = F(iv, 10)
                    if v <= F(1, 2):
                        Ga = (ea + F(1, 2) - v) * Rja + fdiv(v * v, Z2) * t3a
                        Gb = (eb + F(1, 2) - v) * Rjb + fdiv(v * v, Z2) * t3b
                        G_hi = max(Ga, Gb)
                    else:
                        G_hi = t1 + (F(1, 2) - v) * Rjb + fdiv(v * v, Z2) * t3a
                    chi = F(j, 1) + F(1, 2) - v
                    for eta in etas:
                        theta = Z1 - eta
                        ic = fdiv(q * G_hi - chi, eta) + fdiv(q * (G_hi - Z1), theta) + F(1, 2)
                        if eta not in best_ic or ic < best_ic[eta]:
                            best_ic[eta] = ic
            w_lines = [(fdiv(Z1, eta), best_ic[eta]) for eta in etas if eta in best_ic]
            rows.append((ea, eb, d_lo, w_lines))
        cached = (d_cap, rows)
        _W_CACHE_V1[ckey] = cached
    for ea, eb, d_lo, w_lines in cached[1]:
        if d_lo > d_val:
            continue
        ok = False
        for sl, ic in w_lines:
            if sl * d_val + ic <= w_ub:
                ok = True
                break
        req(ok, f"{tag}: w_ub failed on ell in [{ea}, {eb}]")


def verify_U_C_grid(q, d_min, grid_rows, tag):
    """
    Certify exact monotone step upper bounds:
      For each row [e_hi, U_ub, C_ub], certify:
        w(d) - d <= U_ub  and  q*ell - E[B] <= C_ub
      for all d <= d_min + e_hi and all compatible ell >= 1.
    """
    c = Z1 - q
    req(len(grid_rows) >= 20, f"{tag}: grid too coarse")
    prev_e = Z0
    etas = [
        F(11, 100), F(12, 100), F(13, 100), F(14, 100), F(15, 100), F(16, 100),
        F(18, 100), F(20, 100), F(23, 100), F(27, 100), F(32, 100), F(38, 100),
    ]
    nus = [Z0, F(1, 5), F(1, 3), F(1, 2), F(3, 4), Z1]

    # Build a single reusable ell partition up to ell_max of largest e_hi
    max_d = d_min + grid_rows[-1][0]
    ell_max_all = Z1
    while max(lj_v1(q, k, ell_max_all) for k in range(2, 16)) <= max_d:
        ell_max_all += F(1, 10)
    req(max(lj_v1(q, k, ell_max_all) for k in range(2, 16)) > max_d, f"{tag}: max ell bound")
    ell_pts = [F(100 + 2 * k, 100) for k in range(51)]  # 1.00..2.00 step 0.02
    cur = Z2
    while cur < ell_max_all:
        step_e = F(1, 50) if cur < F(35, 10) else F(1, 25)
        cur += step_e
        ell_pts.append(min(cur, ell_max_all))

    # Precompute interval data per ell-subinterval (only 1 min-intercept line per eta!)
    ell_info = []
    for i in range(len(ell_pts) - 1):
        ea, eb = ell_pts[i], ell_pts[i + 1]
        d_lo = d_lb_interval(q, ea, eb, d_min)
        c_nu = []
        for nu in nus:
            best_m = None
            for k in range(2, 14):
                mh = max(ck_v1(q, k, ea) + nu * hk_v1(q, k, ea), ck_v1(q, k, eb) + nu * hk_v1(q, k, eb))
                if best_m is None or mh < best_m:
                    best_m = mh
            c_nu.append((nu, best_m))
        best_ic = {}
        if eb <= Z2:
            for eta in etas:
                theta = Z1 - eta
                for iv in range(0, 11):
                    v = F(iv, 20)
                    chi = F(5, 2) - v
                    c_coeff = fdiv((F(1, 2) - v) + fdiv(v * v, Z2), Z2)
                    p_a = ea + Z2 + fdiv(Z1, ea) + (F(1, 2) - v) * (Z1 + fdiv(Z1, ea)) - eta
                    p_b = eb + Z2 + fdiv(Z1, eb) + (F(1, 2) - v) * (Z1 + fdiv(Z1, eb)) - eta
                    if p_a < c_coeff or p_b < c_coeff:
                        continue
                    num_hi = max(q * p_a + c * c_coeff, q * p_b + c * c_coeff)
                    a_lb = chi - fdiv(eta, Z2) - fdiv(num_hi, theta)
                    ic = fdiv(-a_lb, eta)
                    if eta not in best_ic or ic < best_ic[eta]:
                        best_ic[eta] = ic
        Ra = Z1 + fdiv(Z1, ea)
        Rb = Z1 + fdiv(Z1, eb)
        for j in range(2, 11):
            Rja, Rjb = Ra ** j, Rb ** j
            t1 = max(ea * Rja, eb * Rjb)
            t3a = fdiv(Rja, ea + Z1)
            t3b = fdiv(Rjb, eb + Z1)
            for iv in range(0, 11):
                v = F(iv, 10)
                if v <= F(1, 2):
                    Ga = (ea + F(1, 2) - v) * Rja + fdiv(v * v, Z2) * t3a
                    Gb = (eb + F(1, 2) - v) * Rjb + fdiv(v * v, Z2) * t3b
                    G_hi = max(Ga, Gb)
                else:
                    G_hi = t1 + (F(1, 2) - v) * Rjb + fdiv(v * v, Z2) * t3a
                chi = F(j, 1) + F(1, 2) - v
                for eta in etas:
                    theta = Z1 - eta
                    ic = fdiv(q * G_hi - chi, eta) + fdiv(q * (G_hi - Z1), theta) + F(1, 2)
                    if eta not in best_ic or ic < best_ic[eta]:
                        best_ic[eta] = ic
        u_lines = [(fdiv(Z1 - eta, eta), best_ic[eta]) for eta in etas if eta in best_ic]
        ell_info.append((ea, eb, d_lo, c_nu, u_lines))

    # Certify each row of the monotone grid
    for idx, (e_hi, U_ub, C_ub) in enumerate(grid_rows):
        req(e_hi > prev_e, f"{tag}: grid e_hi not increasing at {idx}")
        prev_e = e_hi
        d_hi = d_min + e_hi
        for (ea, eb, d_lo, c_nu, u_lines) in ell_info:
            if d_lo > d_hi:
                continue
            ok_c = False
            for nu, m_hi in c_nu:
                if (Z1 + nu) * d_hi + m_hi <= C_ub:
                    ok_c = True
                    break
            req(ok_c, f"{tag}: C_ub failed at e_hi={e_hi}, ell in [{ea},{eb}]")
            ok_u = False
            for sl, ic in u_lines:
                if sl * d_hi + ic <= U_ub:
                    ok_u = True
                    break
            req(ok_u, f"{tag}: U_ub failed at e_hi={e_hi}, ell in [{ea},{eb}]")


def verify_bounded_w_line_v1(q, d_min, U0, U1, e_max, tag):
    c = Z1 - q
    iw = d_min + U0
    sw = U1 + Z1
    d_max = d_min + e_max
    ell_max = Z1
    while max(lj_v1(q, k, ell_max) for k in range(2, 16)) <= d_max:
        ell_max += F(1, 10)
    req(max(lj_v1(q, k, ell_max) for k in range(2, 16)) > d_max, f"{tag}: ell_max")
    grid = [F(100 + k, 100) for k in range(101)]
    step_hi = F(1, 50) if e_max <= F(5, 10) else F(1, 25)
    cur = Z2
    while cur < ell_max:
        cur += step_hi
        grid.append(min(cur, ell_max))
    inv_sw = fdiv(Z1, sw)
    etas = [inv_sw, inv_sw + F(1, 100), F(1, 5), F(11, 50), F(1, 4), F(3, 10), F(7, 20), F(2, 5)]
    for i in range(len(grid) - 1):
        ea, eb = grid[i], grid[i + 1]
        d_lo = d_lb_interval(q, ea, eb, d_min)
        if d_lo > d_max:
            continue
        ok = False
        if eb <= Z2:
            for eta in etas:
                theta = Z1 - eta
                for iv in range(0, 11):
                    v = F(iv, 20)
                    chi = F(5, 2) - v
                    c_coeff = fdiv((F(1, 2) - v) + fdiv(v * v, Z2), Z2)
                    p_a = ea + Z2 + fdiv(Z1, ea) + (F(1, 2) - v) * (Z1 + fdiv(Z1, ea)) - eta
                    p_b = eb + Z2 + fdiv(Z1, eb) + (F(1, 2) - v) * (Z1 + fdiv(Z1, eb)) - eta
                    if p_a < c_coeff or p_b < c_coeff:
                        continue
                    num_hi = max(q * p_a + c * c_coeff, q * p_b + c * c_coeff)
                    a_lb = chi - fdiv(eta, Z2) - fdiv(num_hi, theta)
                    if (
                        fdiv(d_lo - a_lb, eta) <= iw + sw * (d_lo - d_min)
                        and fdiv(d_max - a_lb, eta) <= iw + sw * (d_max - d_min)
                    ):
                        ok = True
                        break
                if ok:
                    break
        if ok:
            continue
        Ra = Z1 + fdiv(Z1, ea)
        Rb = Z1 + fdiv(Z1, eb)
        for eta in etas:
            if eta >= Z1:
                continue
            theta = Z1 - eta
            for j in range(2, 10):
                Rja, Rjb = Ra ** j, Rb ** j
                t1 = max(ea * Rja, eb * Rjb)
                t3 = fdiv(Rja, ea + Z1)
                for iv in range(0, 11):
                    v = F(iv, 10)
                    t2 = (F(1, 2) - v) * Rja if v <= F(1, 2) else (F(1, 2) - v) * Rjb
                    G_hi = t1 + t2 + fdiv(v * v, Z2) * t3
                    chi = F(j, 1) + F(1, 2) - v
                    w_lo = fdiv(d_lo - chi + q * G_hi, eta) + fdiv(q * (G_hi - Z1), theta) + F(1, 2)
                    w_hi = fdiv(d_max - chi + q * G_hi, eta) + fdiv(q * (G_hi - Z1), theta) + F(1, 2)
                    if w_lo <= iw + sw * (d_lo - d_min) and w_hi <= iw + sw * (d_max - d_min):
                        ok = True
                        break
                if ok:
                    break
            if ok:
                break
        req(ok, f"{tag}: bounded w-line failed on ell in [{ea}, {eb}]")


def verify_bounded_C_line_v1(q, d_min, c0, g_sl, e_max, tag):
    d_max = d_min + e_max
    ell_max = Z1
    while max(lj_v1(q, k, ell_max) for k in range(2, 16)) <= d_max:
        ell_max += F(1, 10)
    n_steps = 140
    step = fdiv(ell_max - Z1, F(n_steps, 1))
    nus = [Z0, F(1, 5), F(1, 4), F(3, 10), F(34, 100), F(2, 5), F(1, 2), F(3, 5), Z1]
    for i in range(n_steps):
        ea = Z1 + F(i, 1) * step
        eb = ea + step
        d_lo = d_lb_interval(q, ea, eb, d_min)
        if d_lo > d_max:
            continue
        ok = False
        for k in range(2, 14):
            for nu in nus:
                m_hi = max(ck_v1(q, k, ea) + nu * hk_v1(q, k, ea), ck_v1(q, k, eb) + nu * hk_v1(q, k, eb))
                if (
                    (Z1 + nu) * d_lo + m_hi <= c0 + g_sl * (d_lo - d_min)
                    and (Z1 + nu) * d_max + m_hi <= c0 + g_sl * (d_max - d_min)
                ):
                    ok = True
                    break
            if ok:
                break
        req(ok, f"{tag}: bounded C-line failed on ell in [{ea}, {eb}]")


def lookup_grid(grid_rows, e_val):
    for e_hi, u_ub, c_ub in grid_rows:
        if e_val <= e_hi:
            return u_ub, c_ub
    return None, None


def verify_section3_v1(q, s3):
    c = Z1 - q
    d_min = s3["d_min"]
    eta = s3["eta"]
    theta = Z1 - eta
    a_w = s3["a_w"]
    a_ell = s3["a_ell"]
    b_ell = s3["b_ell"]

    req(F(5, 2) - F(11, 2) * q >= d_min, "Sec3: L_0(1) < d_min")
    req(Z2 - F(4, 1) * q >= a_ell + b_ell, "Sec3: L_2(1) < a_ell + b_ell")
    lam_lo, _ = log_gt1_v1(fdiv(Z1, q))
    req(lam_lo > Z1 + b_ell, "Sec3: log(1/q) <= 1 + b_ell")
    E2_ub = fdiv(Z2 - a_ell, Z1 + b_ell)
    req(q <= fdiv(Z1, (Z1 + fdiv(Z1, E2_ub)) ** 2), "Sec3: j=2 vertex bound")
    req(a_ell + Z2 * b_ell >= d_min, "Sec3: a_ell + 2*b_ell < d_min")

    e_hi = euler_e_ub(15)
    req(q * e_hi < theta, "Sec3: q*e >= 1 - eta")
    v = F(1, 20)
    chi = F(49, 20)
    b2_c = fdiv((Z1 - v) ** 2, F(4, 1))
    for ell in (Z1, F(37, 25)):
        R = Z1 + fdiv(Z1, ell)
        p_t = ell + Z2 + fdiv(Z1, ell) + F(9, 20) * R - eta
        req(p_t > b2_c, "Sec3: Case 1 p-monotonicity")
        val = chi - fdiv(eta, Z2) - fdiv(q * p_t + c * b2_c, theta)
        req(val > a_w, "Sec3: Prop 3.1 Case 1")
    _, r_hi = log_gt1_v1(F(62, 37), terms=13)
    req(r_hi < F(51623, 100000), "Sec3: r_hi")
    req(fdiv(Z1, r_hi) > F(1937, 1000), "Sec3: 1/r_hi")
    req(F(4, 27) < F(385, 1000) ** 2, "Sec3: 2/(3*sqrt(3))")
    beta0 = fdiv(r_hi, Z2)
    req(fdiv(beta0 * beta0, F(10, 1)) < F(7, 1000), "Sec3: sinh ratio")
    sinh_err = fdiv(fdiv(F(385, 1000), Z2) * fdiv(beta0 * beta0, F(6, 1)), Z1 - F(7, 1000))
    val2 = (fdiv(Z1, r_hi) - F(37, 25)) - eta * (F(1, 2) - fdiv(q, theta)) - sinh_err
    req(val2 > a_w, "Sec3: Prop 3.1 Case 2")

    # Bounded-e lines for global & j>=4
    verify_bounded_w_line_v1(q, d_min, s3["U0_g"], s3["U1_g"], s3["e_max_g"], "Sec3 global w-line")
    verify_bounded_C_line_v1(q, d_min, s3["c0_g"], s3["G2_g"], s3["e_max_g"], "Sec3 global C-line")
    verify_bounded_w_line_v1(q, d_min, s3["U0_4"], s3["U1_4"], s3["e_max_w4"], "Sec3 j>=4 w-line")
    verify_bounded_C_line_v1(q, d_min, s3["c0_4"], s3["G4"], s3["e_max_c4"], "Sec3 j>=4 C-line")

    # Monotone exact step grid for local Prop 4.2
    verify_U_C_grid(q, d_min, s3["grid_rows"], "Sec3 U/C grid")

    # Prop 3.2 (mu-gaps)
    vartheta = s3["vartheta"]
    mu_slope = s3["mu_slope"]
    req(fdiv((Z1 - vartheta) ** 2, Z2) > mu_slope, "Sec3: mu_slope too large")
    log_vq_lo, _ = log_gt1_v1(fdiv(vartheta, q), terms=13)
    req(log_vq_lo > vartheta, "Sec3: log(vartheta/q) <= vartheta")
    for mu0, ell0, target in [
        (F(4, 1), F(7, 5), F(40, 100)),
        (F(5, 1), F(33, 20), F(44, 100)),
        (F(6, 1), Z2, F(454, 1000)),
    ]:
        val = (fdiv(c * c, Z2) - mu_slope) * mu0 + fdiv(c, Z2) - q * ell0
        req(val > target, f"Sec3: Prop 3.2 j=0 at mu={mu0}")
    coeff_inv_ell = fdiv(vartheta, F(12, 1)) + F(1, 8)
    req(q * (Z1 + fdiv(Z1, F(33, 20))) < vartheta, "Sec3: U_1(1.65)")
    req(q * (F(4, 3) ** 2) > vartheta, "Sec3: U_2(3)")
    rows_mu = [
        (F(4, 1), F(7, 5), None, q, F(5, 100), F(10, 100)),
        (F(5, 1), F(33, 20), F(5, 2), F(428, 1000), F(1175, 10000), F(6, 100)),
        (F(5, 1), F(5, 2), None, F(364, 1000), F(8, 100), F(6, 100)),
        (F(6, 1), Z2, F(9, 4), F(442, 1000), F(152, 1000), F(46, 1000)),
        (F(6, 1), F(9, 4), F(5, 2), F(429, 1000), F(1455, 10000), F(46, 1000)),
        (F(6, 1), F(5, 2), F(3, 1), F(408, 1000), F(133, 1000), F(46, 1000)),
        (F(6, 1), F(3, 1), None, F(383, 1000), F(11, 100), F(46, 1000)),
    ]
    for mu0, ell_l, ell_r, v_lo, zeta, brk_ub in rows_mu:
        if ell_r is not None:
            req(q * (Z1 + fdiv(Z1, ell_r)) >= v_lo, "Sec3: v_lo ell_r")
        elif ell_l > F(7, 5):
            req(fdiv(vartheta, Z1 + fdiv(Z1, ell_l)) >= v_lo, "Sec3: v_lo ell_l")
        else:
            req(q >= v_lo, "Sec3: v_lo q")
        rhs1 = mu0 * v_lo * v_lo + fdiv(Z2 * (ell_l + F(1, 2)), F(3, 1) * (ell_l + Z1)) - F(1, 2)
        req(F(8, 1) * zeta <= rhs1 and F(8, 1) * zeta <= ell_l, "Sec3: 8*zeta")
        req(coeff_inv_ell * ell_l > Z2 * zeta, "Sec3: bracket mono")
        brk = fdiv(coeff_inv_ell, ell_l) - fdiv(zeta, ell_l * ell_l)
        req(brk < brk_ub, "Sec3: bracket ub")


def verify_section4_global_v1(q, s3, s4g):
    c = Z1 - q
    d_min = s3["d_min"]
    xmax = Z1 - d_min
    tau = s4g["tau_global"]
    M_glob = s4g["M_global"]

    U0, U1 = s3["U0_g"], s3["U1_g"]
    c0_C, G2 = s3["c0_g"], s3["G2_g"]
    U0_4, U1_4 = s3["U0_4"], s3["U1_4"]
    c0_4, G4 = s3["c0_4"], s3["G4"]

    req(Z2 * xmax <= s3["e_max_g"], "Sec4G: 2*xmax > e_max_g")
    req(F(4, 1) * xmax <= s3["e_max_w4"], "Sec4G: 4*xmax > e_max_w4")
    req(F(7, 1) * xmax <= s3["e_max_c4"], "Sec4G: 7*xmax > e_max_c4")
    req(lj_v1(q, 4, F(230, 100)) > Z1, "Sec4G: L_4(2.30) <= 1")
    req(s3["a_ell"] + F(3, 1) * s3["b_ell"] > Z1, "Sec4G: a_ell + 3*b_ell <= 1")

    # Verify piecewise linear B_*(x) envelope
    pieces = s4g["B_pieces"]
    req(len(pieces) >= 2 and pieces[0][0] == Z0 and pieces[-1][1] == xmax, "Sec4G: B_pieces endpoints")
    for idx in range(len(pieces) - 1):
        req(pieces[idx][1] == pieces[idx + 1][0], "Sec4G: B_pieces contiguous")
    for xl, xr, b0, b1 in pieces:
        req(xl < xr and b0 + b1 * xl > tau, "Sec4G: B_piece > tau")

    # Subcase B (p*ell <= tau) on [1, 2.10] and [2.10, 2.30]
    C_le21 = s4g["C_le21"]
    for l, r, k in [(Z1, F(8, 5), 2), (F(8, 5), F(21, 10), 3)]:
        req(ck_v1(q, k, l) <= C_le21 and ck_v1(q, k, r) <= C_le21, "Sec4G: C_le21")
    req(d_min + C_le21 <= tau, "Sec4G: d_min + C_le21 <= tau")
    for xl, xr, b0, b1 in pieces:
        p_subB = [(b0 - tau) * (d_min + tau), Z2 * (b0 - tau) + b1 * (d_min + tau) - Z1, Z2 * b1]
        check_poly_pos(p_subB, xl, xr, f"Sec4G SubB [{xl},{xr}]")

    x_lo_21 = lj_v1(q, 4, F(21, 10)) - d_min
    C100_230 = s4g["C100_230"]
    req(
        ck_v1(q, 3, F(21, 10)) + hk_v1(q, 3, F(21, 10)) <= C100_230
        and ck_v1(q, 3, F(230, 100)) + hk_v1(q, 3, F(230, 100)) <= C100_230,
        "Sec4G: C100_230",
    )
    for xl, xr, b0, b1 in pieces:
        seg_l = max(xl, x_lo_21)
        if seg_l > xr:
            continue
        subB_230 = tau + fdiv(Z2 + C100_230 - tau, F(3, 1) * (d_min + seg_l) + C100_230)
        req(subB_230 < b0 + b1 * seg_l, "Sec4G: SubB [2.10,2.30]")

    # Subcase A (p*ell > tau): ell in [1, 2.30]
    ell_grid = [F(100 + 2 * k, 100) for k in range(66)]  # 1.00..2.30 step 0.02
    for i in range(len(ell_grid) - 1):
        ea, eb = ell_grid[i], ell_grid[i + 1]
        d1_lo = d_lb_interval(q, ea, eb, d_min)
        x_lo = max(Z0, d1_lo - d_min)
        if x_lo > xmax:
            continue
        c0_hi = min(max(ck_v1(q, k, ea), ck_v1(q, k, eb)) for k in (2, 3))
        c1_hi = min(
            max(ck_v1(q, k, ea) + hk_v1(q, k, ea), ck_v1(q, k, eb) + hk_v1(q, k, eb))
            for k in (2, 3)
        )
        qH_hi = min(
            max(q * ea + hk_v1(q, k, ea), q * eb + hk_v1(q, k, eb))
            for k in (2, 3)
        )
        A_i = tau * (Z1 - fdiv(Z1, eb)) + q

        def seg_ok(b0, b1, sl, sr, a_s, b_s, use_410):
            xk = fdiv(-a_s, b_s)
            if sl <= xk and not (A_i <= b0 + b1 * sl):
                return False
            ql = max(sl, xk)
            if ql <= sr:
                if not use_410:
                    den = [d_min + tau + a_s, Z1 + b_s]
                    ns = c
                else:
                    K10 = c + tau - d_min - qH_hi
                    if sr >= K10:
                        return False
                    den = [a_s + K10, b_s - Z1]
                    ns = fdiv(q, ea)
                if p_eval(den, ql) <= Z0 or p_eval(den, sr) <= Z0:
                    return False
                p_ex = p_sub(p_mul([b0 - A_i, b1], den), p_scale([a_s, b_s], ns))
                if ql == sr:
                    return p_eval(p_ex, ql) > Z0
                if min(mobius_v1(p_ex, ql, sr)) <= Z0:
                    return False
            return True

        for xl, xr, b0, b1 in pieces:
            sl = max(x_lo, xl)
            if sl > xr:
                continue
            ok = (
                seg_ok(b0, b1, sl, xr, d_min + c0_hi - tau, Z1, False)
                or seg_ok(b0, b1, sl, xr, Z2 * d_min + c1_hi - tau, Z2, False)
                or seg_ok(b0, b1, sl, xr, d_min + c0_hi - tau, Z1, True)
                or seg_ok(b0, b1, sl, xr, Z2 * d_min + c1_hi - tau, Z2, True)
            )
            req(ok, f"Sec4G: B_* failed on ell in [{ea},{eb}], x in [{sl},{xr}]")

    # Terms j >= 2 in Global Prop 4.1 via exact certified monotone U/C grid + concave F_4 tangent!
    U0_4, U1_4, c0_4, G4 = s3["U0_4"], s3["U1_4"], s3["c0_4"], s3["G4"]
    grid_rows = s3["grid_rows"]
    cE4 = fdiv(U1_4, Z2) + Z1
    dE4 = fdiv(U1_4, Z2) - G4
    req(dE4 > Z0, "Sec4G: dE4 > 0")
    A_j = lambda j: U0_4 + fdiv(U1_4, Z2) * xmax * F(j + 1, 1) - d_min * F(j - 1, 1) - tau
    req(A_j(8) <= Z0, "Sec4G: A_8 > 0")
    req(fdiv(U1_4, Z2) * xmax < d_min, "Sec4G: A_j decreasing in j")
    req((fdiv(U1_4, Z2) - G4) * xmax > Z0, "Sec4G: D_j increasing in j")
    A4 = A_j(4)
    D4 = (U0_4 - c0_4) + F(5, 2) * U1_4 * xmax - F(4, 1) * G4 * xmax
    E3_max = fdiv(A4, cE4)
    req(D4 - dE4 * E3_max > Z0, "Sec4G: D4_min > 0")
    E0 = s4g["E0_g"]
    req(Z0 <= E0 <= E3_max, "Sec4G: E0 out of range")
    den_E0 = D4 - dE4 * E0
    f4_0 = fdiv(q * (A4 - cE4 * E0), den_E0)
    sl_4 = fdiv(q * (cE4 * D4 - dE4 * A4), den_E0 * den_E0)
    req(cE4 * D4 > dE4 * A4, "Sec4G: F4 concave")
    req(sl_4 > F(32, 100), "Sec4G: sl_4 <= 0.32")
    check_quad_pos_all(
        F(32, 100) * (U1_4 - G4),
        F(32, 100) * (U0_4 - c0_4) - q * U1_4,
        q * (F(3, 1) * d_min + tau - U0_4),
        "Sec4G: F_i <= 0.32*e_i",
    )

    def g_U_ub(ev):
        u_ub, _ = lookup_grid(grid_rows, ev)
        return u_ub if u_ub is not None else U0_4 + U1_4 * ev

    def g_C_ub(ev):
        _, c_ub = lookup_grid(grid_rows, ev)
        return c_ub if c_ub is not None else c0_4 + G4 * ev

    # Unified exact 3D (x, y, z) box prover over each B_piece [xl, xr]:
    # B_*(x) + (F_2)_+ + (F_3)_+ + (f4_0 + sl_4*(E0 - x - y - z))_+ < M_glob
    for p_idx, (pxl, pxr, b0, b1) in enumerate(pieces):
        stack = [(pxl, pxr, Z0, Z2 * xmax, Z0, F(3, 1) * xmax, 0)]
        vis = 0
        while stack:
            vis += 1
            req(vis <= 8000, f"Sec4G piece{p_idx}: exceeded 8000 boxes")
            xl, xr, yl, yr, zl, zr, depth = stack.pop()
            if xl + yl > Z2 * xmax or xl + yl + zl > F(3, 1) * xmax:
                continue
            B_ub = max(b0 + b1 * xl, b0 + b1 * xr)
            R2_lo = d_min + xl + tau
            U2 = min(g_U_ub(yr), g_U_ub(zr) + zr - yl)
            C2 = g_C_ub(yr)
            if U2 <= R2_lo:
                f2_ub = Z0
            elif R2_lo > C2:
                f2_ub = fdiv(q * (U2 - R2_lo), U2 - C2)
            else:
                f2_ub = q + fdiv(c * (C2 - R2_lo), d_min + yl + C2)
            e4_ub = max(Z0, F(4, 1) * xmax - xl - yl - zl)
            U3 = min(g_U_ub(zr), g_U_ub(e4_ub) + e4_ub - zl)
            C3 = g_C_ub(zr)
            R3_lo = Z2 * d_min + xl + yl + tau
            if U3 <= R3_lo:
                f3_ub = Z0
            elif R3_lo > C3:
                f3_ub = fdiv(q * (U3 - R3_lo), U3 - C3)
            else:
                f3_ub = q + fdiv(c * (C3 - R3_lo), d_min + zl + C3)
            f4_ub = max(Z0, f4_0 + sl_4 * (E0 - xl - yl - zl))
            if B_ub + f2_ub + f3_ub + f4_ub < M_glob:
                continue
            req(depth < 20, f"Sec4G piece{p_idx}: failed at depth {depth}: {B_ub+f2_ub+f3_ub+f4_ub} >= {M_glob}")
            ws = [(xr - xl) * F(4, 1), yr - yl, zr - zl]
            if ws[0] >= ws[1] and ws[0] >= ws[2]:
                xm = fdiv(xl + xr, Z2)
                stack.append((xl, xm, yl, yr, zl, zr, depth + 1))
                stack.append((xm, xr, yl, yr, zl, zr, depth + 1))
            elif ws[1] >= ws[2]:
                ym = fdiv(yl + yr, Z2)
                stack.append((xl, xr, yl, ym, zl, zr, depth + 1))
                stack.append((xl, xr, ym, yr, zl, zr, depth + 1))
            else:
                zm = fdiv(zl + zr, Z2)
                stack.append((xl, xr, yl, yr, zl, zm, depth + 1))
                stack.append((xl, xr, yl, yr, zm, zr, depth + 1))


def verify_section5_v1(q, s3, s4g, s5):
    c = Z1 - q
    d_min = s3["d_min"]
    eta = s3["eta"]
    a_w = s3["a_w"]
    mu_slope = s3["mu_slope"]
    M_glob = s4g["M_global"]
    n2_c = fdiv(c * c, Z2) - q * q
    c_half = fdiv(c, Z2)
    q_half = fdiv(q, Z2)
    req(q < F(1, 3) + F(1, 1500000), "Sec5: BC 12.4 hyp")
    c_H = s5["c_H"]
    req(n2_c - c_H * q * q > Z0, "Sec5: Lemma 5.1 check 1")
    req(n2_c + mu_slope - c_H * q * q - c_H * q >= Z0, "Sec5: Lemma 5.1 check 2")
    const_n4 = c_half + F(454, 1000)
    kappa_n4 = (Z1 + c_H) * q_half

    h3_c1 = Z2 + q + fdiv(Z2 * n2_c, q) + c_half + q_half
    req((Z1 - F(168, 1000)) ** 2 < c, "Sec5: Case 1 p_3")
    mu3_c1 = F(1000, 168)
    req(mu3_c1 > F(5, 1), "Sec5: Case 1 mu_3 > 5")
    req(h3_c1 + mu_slope * mu3_c1 + F(44, 100) > F(4, 1) + M_glob, "Sec5: Case 1")

    H0 = lambda z: F(4, 1) - fdiv(F(6, 1) * q, Z1 + z)
    r_n2 = s5["r_n2"]
    req(fdiv(n2_c, q * q) > r_n2, "Sec5: Case 2 r_n2")
    S_fn = lambda z: H0(z) + c_half + r_n2 * (H0(z) - fdiv(q, z))
    z0 = F(1000, 6065)
    req(F(6, 1) * q - fdiv(n2_c, z0 * z0) < Z0, "Sec5: Case 2a mono")
    req(H0(z0) + c_half + fdiv(n2_c, z0) + F(454, 1000) + fdiv(mu_slope, z0) > F(4, 1) + M_glob, "Sec5: Case 2a")
    req(r_n2 * q > mu_slope, "Sec5: Case 2b mono")
    req(S_fn(z0) + F(454, 1000) + fdiv(mu_slope, z0) > F(4, 1) + M_glob, "Sec5: Case 2b")
    z1 = F(1715, 10000)
    req(fdiv(Z1, z1) > F(5, 1), "Sec5: Case 2c mu_3 > 5")
    req(S_fn(F(1, 6)) + F(44, 100) + fdiv(mu_slope, z1) > F(4, 1) + M_glob, "Sec5: Case 2c")
    h3_2d = S_fn(z1)
    req(h3_2d + a_w + eta * h3_2d > F(4, 1) + M_glob, "Sec5: Case 2d")

    h2_m4 = Z2 + fdiv(Z1, Z2 * (F(4, 1) + M_glob) - Z1)
    H_m4 = h2_m4 + d_min
    req(fdiv(c * (H_m4 + q_half), q) > F(6, 1), "Sec5: Case 3 m=4 mu_4 > 6")
    req((Z1 + c_H) * H_m4 + const_n4 + kappa_n4 > F(5, 1) + M_glob, "Sec5: Case 3 m=4")
    H_m5 = Z2 + Z2 * d_min
    req(fdiv(c * (H_m5 + q_half), q) > F(6, 1), "Sec5: Case 3 m=5 mu_m > 6")
    req((Z1 + c_H) * H_m5 + const_n4 + kappa_n4 > F(6, 1) + M_glob, "Sec5: Case 3 m=5")
    req((Z1 + c_H) * d_min > Z1, "Sec5: Case 3 induction")


def verify_section6_l5_v1(q, s3, s4g, s62):
    c = Z1 - q
    d_min = s3["d_min"]
    mu_slope = s3["mu_slope"]
    M_glob = s4g["M_global"]
    n2_c = fdiv(c * c, Z2) - q * q
    b_c = n2_c + mu_slope
    b_cut = s62["b_cut"]
    u_max = s62["u_max"]
    r_s = s62["r_s"]

    _, log_1pb_hi = log_gt1_v1(Z1 + b_cut, terms=13)
    log_inv_lo, _ = log_gt1_v1(fdiv(Z1, Z1 - c * u_max), terms=13)
    req(fdiv(u_max, b_cut) * log_1pb_hi < log_inv_lo, "Sec6.2: Lemma 6.4 eq:T3c")
    t_lo = fdiv(Z1, Z2 * (Z2 + M_glob) - Z1)
    req(c * t_lo > b_cut, "Sec6.2: r_lo > b_cut")
    req(fdiv(u_max * q, Z1 + Z2 * b_cut) < F(1, 6), "Sec6.2: 1/b > 6")
    req(fdiv(Z1 + Z2 * c * q, Z2 * q) - fdiv(b_c, b_cut * b_cut) < Z0, "Sec6.2: b-mono")

    Lam = lambda r: fdiv(Z1 + r + b_cut * (Z1 + Z2 * c * r), q)
    lam_slope = fdiv(Z1 + Z2 * c * b_cut, q)
    req(F(-3, 1) + (n2_c + fdiv(b_c, u_max)) * lam_slope < Z0, "Sec6.2: r-mono")
    h6_1a = (F(4, 1) - F(6, 1) * q) + F(3, 1) * (q - r_s) + d_min + c + F(454, 1000) + n2_c * Lam(r_s) + fdiv(b_c, b_cut)
    h6_1b = (F(4, 1) - F(6, 1) * q) + F(3, 1) * (q - r_s) + d_min + c + F(454, 1000) + (n2_c + fdiv(b_c, u_max)) * Lam(r_s)
    h6_2a = F(3, 2) + r_s + fdiv(c, Z2) + F(454, 1000) + fdiv(Lam(r_s), Z2) + fdiv(b_c, b_cut)
    h6_2b = F(3, 2) + r_s + fdiv(c, Z2) + F(454, 1000) + (F(1, 2) + fdiv(b_c, u_max)) * Lam(r_s)
    for val in (h6_1a, h6_1b, h6_2a, h6_2b):
        req(val > F(6, 1) + M_glob, "Sec6.2: Prop 6.5")


def verify_section7_v1(q, s3, s4g, s5, s7):
    c = Z1 - q
    d_min = s3["d_min"]
    mu_slope = s3["mu_slope"]
    M_glob = s4g["M_global"]
    n2_c = fdiv(c * c, Z2) - q * q
    b_c = n2_c + mu_slope
    c_H = s5["c_H"]
    const_n4 = fdiv(c, Z2) + F(454, 1000)

    t_lo = fdiv(Z1, Z2 * (Z2 + M_glob) - Z1)
    h1_lo = Z1 + t_lo
    b0_6 = fdiv(Z1, Z2 * (F(6, 1) + M_glob - h1_lo) - Z1)
    b0_7 = fdiv(Z1, Z2 * (F(7, 1) + M_glob - h1_lo) - Z1)
    W_fn = lambda r, b0: fdiv(Z1 + r + b0 * (Z1 + Z2 * c * r), q)
    req(W_fn(c * t_lo, b0_7) > F(4, 1), "Sec7: W > 4")

    h5_0 = (F(4, 1) - F(6, 1) * q) + Z2 * d_min + F(40, 100) + mu_slope * W_fn(q, b0_6)
    req(F(3, 1) - fdiv(mu_slope * (Z1 + Z2 * c * b0_6), q) > fdiv(Z1, c), "Sec7: Lemma 7.1 slope")
    H_71 = h5_0 - (Z1 + q)
    req(fdiv(c * H_71, q) > F(6, 1), "Sec7: Lemma 7.1 mu_6 > 6")
    req(h5_0 + const_n4 + c_H * H_71 > F(7, 1) + M_glob, "Sec7: Lemma 7.1")

    X6_0 = (F(4, 1) - F(6, 1) * q) + d_min + fdiv(c, Z2) + F(40, 100) + b_c * W_fn(q, b0_6)
    X6_1 = F(3, 1) - fdiv(b_c * (Z1 + Z2 * c * b0_6), q)
    X7_0 = (F(4, 1) - F(6, 1) * q) + F(3, 1) * d_min + F(40, 100) + mu_slope * W_fn(q, b0_7)
    X7_1 = F(3, 1) - fdiv(mu_slope * (Z1 + Z2 * c * b0_7), q)
    X8_0 = (F(4, 1) - F(6, 1) * q) + F(5, 1) * d_min
    X8_1 = F(3, 1)
    om_max = q * q
    inv_c = fdiv(Z1, c)
    req(X6_1 - inv_c > F(55, 100), "Sec7: Lemma 7.2 X6 slope")
    H_min_all = min(X6_0, X7_0, X8_0) - (Z1 + q)
    H_s_all = min(X6_1, X7_1, X8_1) - inv_c
    req(H_min_all > F(360, 100) and H_s_all > F(55, 100), "Sec7: Lemma 7.3 H hyp")

    req(F(76, 100) * q < F(24, 100), "Sec7: Lemma 7.3 Step 4 coeff")
    q_qp = q + q * q
    a_z = H_min_all
    b_z = H_s_all + Z1 + F(76, 100) * H_min_all
    c_z0 = n2_c - F(32, 10000)
    c_z1 = c - F(8, 100)
    req(c_z0 - c_z1 * om_max > Z0, "Sec7: Lemma 7.3 c_z > 0")
    for gam in (Z0, om_max):
        mu_lo = H_min_all + H_s_all * gam + fdiv(c, Z2) + F(3, 2) * gam + fdiv((c_z0 - c_z1 * gam) * (a_z + b_z * gam), q_qp)
        req(mu_lo > F(5, 1), "Sec7: Lemma 7.3 mu > 5")

    req(fdiv(Z2 * q + F(1, 5), Z1 - (q + F(1, 5)) ** 2) < F(11, 10), "Sec7: Lemma 7.3 Step 5")
    a_v = mu_slope * (Z1 - om_max)
    const_s6 = fdiv(c, Z2) + F(44, 100) - F(11, 10) * mu_slope
    C0_lat, C1_lat = s7["C0_lat"], s7["C1_lat"]
    for gam in (Z0, om_max):
        C_g = C0_lat - C1_lat * gam
        req(n2_c - c * gam >= C_g * q * q, "Sec7: Step 6a")
        req(n2_c + a_v - c * gam >= C_g * (q * q + q * (Z1 - gam)), "Sec7: Step 6b")
    for l_val, X0, X1 in [(6, X6_0, X6_1), (7, X7_0, X7_1), (8, X8_0, X8_1)]:
        for om in (Z0, om_max):
            hx = X0 + X1 * om
            H = hx - (Z1 + q + fdiv(om, c))
            b_g0 = hx + const_s6 + C0_lat * H
            b_gom = hx + const_s6 + F(3, 2) * om + (C0_lat - C1_lat * om) * (H + om)
            req(min(b_g0, b_gom) > F(l_val + 1, 1) + M_glob, f"Sec7: Prop 7.4 l={l_val}")
    req(d_min * (Z1 + C0_lat - C1_lat * om_max) > Z1, "Sec7: Prop 7.4 induction")


def certify_K_tangents_v1(x0, K3, tag):
    fx0 = F(-21, 1) * (x0 ** 3) + F(7, 1) * (x0 ** 4) - (x0 ** 5)
    fpx0 = F(-63, 1) * (x0 ** 2) + F(28, 1) * (x0 ** 3) - F(5, 1) * (x0 ** 4)
    k0 = F(21, 1) + (fx0 - fpx0 * x0) + F(1, 1000000)
    k1 = F(-35, 1) + fpx0
    p_Kdiff = [k0 - F(21, 1), k1 + F(35, 1), Z0, F(21, 1), F(-7, 1), Z1]
    if x0 > Z0:
        check_poly_pos(p_Kdiff, Z0, x0, f"{tag} K>G [0,x0]")
    if x0 < Z1:
        check_poly_pos(p_Kdiff, x0, Z1, f"{tag} K>G [x0,1]")

    if K3 == 5:
        gx0 = F(10, 1) * x0 - F(15, 1) * (x0 ** 2) + F(9, 1) * (x0 ** 3) - Z2 * (x0 ** 4)
        gpx0 = F(10, 1) - F(30, 1) * x0 + F(27, 1) * (x0 ** 2) - F(8, 1) * (x0 ** 3)
        m0 = (gx0 - gpx0 * x0) + F(1, 1000000)
        m1 = gpx0
        p_K1diff = [m0, m1 - F(10, 1), F(15, 1), F(-9, 1), Z2]
    else:
        req(K3 == 4, f"{tag}: invalid K3={K3}")
        gx0 = F(-12, 1) + F(28, 1) * x0 - F(27, 1) * (x0 ** 2) + F(12, 1) * (x0 ** 3) - Z2 * (x0 ** 4)
        gpx0 = F(28, 1) - F(54, 1) * x0 + F(36, 1) * (x0 ** 2) - F(8, 1) * (x0 ** 3)
        m0 = (gx0 - gpx0 * x0) + F(1, 1000000)
        m1 = gpx0
        p_K1diff = [m0 + F(12, 1), m1 - F(28, 1), F(27, 1), F(-12, 1), Z2]
    if x0 > Z0:
        check_poly_pos(p_K1diff, Z0, x0, f"{tag} K1>poly [0,x0]")
    if x0 < Z1:
        check_poly_pos(p_K1diff, x0, Z1, f"{tag} K1>poly [x0,1]")
    return (k0, k1), (m0, m1)


def verify_B0_box_v1(
    Q, hl, hr, g_min, g0, al_lo, al_hi_b, F_lo_b, f0, f1, a_hi_ub, extra_f,
    rho_min, delta0, tau, B0, C_xi, tag
):
    """
    Exact zero-float rational interval certification of:
      s * H_new(h, g, alpha, F, C', rho) - C_xi * (Q - rho) < B0 + (2 + delta0 - tau) * (g0 - g)
    over all feasible (h, g, alpha, F, C', rho) using the 4 new pairwise-disjoint prefix families
    (12w4/21w4, 134/143 B_13, 134w/143w B_13, 14w) and exact constraints:
      h <= g <= g0, g >= g_min, F <= f0 - f1*h, C' <= min(alpha - F, C*a_hi_ub/g, F/g, rho - C),
      s in [1/(1+Q), 1/(1+rho)].
    """
    Y_eff = Z2 + delta0 - tau
    one_p_Q = Z1 + Q
    F_hi_top = f0 - f1 * hl
    req(F_hi_top >= F_lo_b, f"{tag}: F range empty")
    Cp_top = min(al_hi_b - F_lo_b, Q - rho_min * hl)
    req(Cp_top >= Z0 and C_xi >= Z0, f"{tag}: Cp_top/C_xi < 0")
    req(g0 < F(1, 2), f"{tag}: g0 >= 1/2")
    c53 = F(5, 1) + F(3, 1) * extra_f
    c33 = F(3, 1) + F(3, 1) * extra_f

    # 5D box prover on (h, g, F, C', rho): alpha is eliminated exactly since M is
    # non-increasing in alpha > 0 and every feasible point satisfies alpha >= max(al_lo, C' + F).
    stack = [((hl, hr), (g_min, g0), (F_lo_b, F_hi_top), (Z0, Cp_top), (rho_min, Q), 0)]
    max_nodes = 8000
    visited = 0
    while stack:
        visited += 1
        req(visited <= max_nodes, f"{tag}: B0 box prover exceeded {max_nodes} nodes")
        ih, ig, iF, iCp, irho, depth = stack.pop()
        if ig[1] < ih[0]:
            continue
        ig = (max(ig[0], ih[0]), ig[1])
        if ig[0] > ig[1]:
            continue
        f_ub_box = f0 - f1 * ih[0]
        iF = (iF[0], min(iF[1], f_ub_box))
        if iF[0] > iF[1]:
            continue
        iC = iv_mul(irho, ih)
        cp_cap = min(
            al_hi_b - iF[0],
            fdiv(iC[1] * a_hi_ub, ig[0]),
            fdiv(iF[1], ig[0]),
            irho[1] - iC[0],
        )
        iCp = (iCp[0], min(iCp[1], cp_cap))
        if iCp[0] > iCp[1]:
            continue
        al_lo_n = max(al_lo, iCp[0] + iF[0])
        if al_lo_n > al_hi_b:
            continue
        al_hi_n = min(al_hi_b, max(al_lo, iCp[1] + iF[1]))
        ial = (al_lo_n, al_hi_n)
        iCpC = iv_add(iC, iCp)
        ibeta = iv_add(iv_sub((Q, Q), (F(4, 1) * iC[0], F(4, 1) * iC[1])), iv_mul((Z2 * ih[0], Z2 * ih[1]), iCpC))
        iCF = iv_add(iC, iF)
        if ibeta[1] < iCF[0]:
            continue

        # Exact (1 + rho)-scaled (g, rho)-centered identity (zero wrapping in g and rho):
        gm = fdiv(ig[0] + ig[1], Z2)
        dg = fdiv(ig[1] - ig[0], Z2)
        rm = fdiv(irho[0] + irho[1], Z2)
        dr = fdiv(irho[1] - irho[0], Z2)
        i_ph = (ih[0] * c53, ih[1] * c53)
        i_qh = (Z2 * ih[0] + c33, Z2 * ih[1] + c33)
        i_1pr = (Z1 + irho[0], Z1 + irho[1])
        i_kCp_m = iv_sub(i_ph, (gm * i_qh[0], gm * i_qh[1]))
        shift_m = F(4, 1) * gm + Y_eff * (g0 - gm) + B0
        i_rc = iv_sub(
            iv_mul(ih, iv_add((F(-5, 1) + F(6, 1) * gm, F(-5, 1) + F(6, 1) * gm), i_kCp_m)),
            (shift_m, shift_m),
        )
        r_shift = C_xi * (Z2 * rm + Z1 - Q)
        i_rlin = iv_add(i_rc, (r_shift, r_shift))
        f_rho_hi = (
            rm * i_rc[1] - C_xi * (Z1 + rm) * (Q - rm)
            + dr * max(abs(i_rlin[0]), abs(i_rlin[1]))
            + C_xi * dr * dr
        )
        M_gm = (
            (Z2 - gm) * Q - Y_eff * (g0 - gm) - B0
            + f_rho_hi
            + iv_mul(iCp, i_kCp_m)[1]
            + Z2 * (Z1 - gm) * iF[1]
            - gm * ial[0]
        )
        i_Ag = iv_add(
            iv_sub(
                iv_sub(iv_sub((-Q, -Q), iv_mul(iCp, i_qh)), (Z2 * iF[0], Z2 * iF[1])),
                ial,
            ),
            iv_add(
                iv_mul(irho, iv_sub(iv_mul(ih, (F(6, 1) - i_qh[1], F(6, 1) - i_qh[0])), (F(4, 1), F(4, 1)))),
                (Y_eff * i_1pr[0], Y_eff * i_1pr[1]),
            ),
        )
        g_err = dg * max(abs(i_Ag[0]), abs(i_Ag[1]))

        # 4 new nonnegative S slack terms (lower bounds only!)
        igmh = iv_pos(iv_sub(ig, ih))
        i_rem = iv_pos(iv_sub(irho, iCpC))
        i_h_del = iv_add(ih, iv_div(iCp, irho))
        s4_lo = Z2 * i_rem[0] * igmh[0] * i_h_del[0]

        i_ratio2 = iv_div(iv_add(iCp, iF), ial)
        s2e_lo = Z2 * iF[0] * max(Z0, Z1 - i_ratio2[1])

        i_FgCp = iv_pos(iv_sub(iF, iv_mul(ig, iCp)))
        i_gF_m_inv = iv_sub(iv_div(ig, iF), iv_div((Z1, Z1), ial))
        s2b_lo = Z2 * i_FgCp[0] * max(Z0, (iCp[0] + iF[0]) * i_gF_m_inv[0])

        if ibeta[0] > Z0 and ibeta[0] >= iCF[0]:
            s1b_lo = max(Z0, ibeta[0] - iCF[1]) * max(Z0, fdiv(iCF[0], ibeta[1]) - (Z1 - ig[0]))
        else:
            s1b_lo = Z0

        M_hi = M_gm + g_err - s4_lo - s2e_lo - s2b_lo - s1b_lo
        R_lo = B0 + Y_eff * (g0 - ig[1]) + C_xi * (Q - irho[1])
        ok_box = M_hi < Z0
        if ok_box and R_lo < Z0:
            i_rc_Q = iv_add(
                iv_sub(
                    iv_mul(ih, iv_add((F(-5, 1) + F(6, 1) * gm, F(-5, 1) + F(6, 1) * gm), i_kCp_m)),
                    (F(4, 1) * gm, F(4, 1) * gm),
                ),
                (one_p_Q * C_xi, one_p_Q * C_xi),
            )
            M_gm_Q = (
                (Z2 - gm) * Q - one_p_Q * (B0 + Y_eff * (g0 - gm) + C_xi * Q)
                + iv_mul(irho, i_rc_Q)[1]
                + iv_mul(iCp, i_kCp_m)[1]
                + Z2 * (Z1 - gm) * iF[1]
                - gm * ial[0]
            )
            i_Ag_Q = iv_add(
                iv_sub(
                    iv_sub(iv_sub((-Q, -Q), iv_mul(iCp, i_qh)), (Z2 * iF[0], Z2 * iF[1])),
                    ial,
                ),
                iv_add(
                    iv_mul(irho, iv_sub(iv_mul(ih, (F(6, 1) - i_qh[1], F(6, 1) - i_qh[0])), (F(4, 1), F(4, 1)))),
                    (Y_eff * one_p_Q, Y_eff * one_p_Q),
                ),
            )
            g_err_Q = dg * max(abs(i_Ag_Q[0]), abs(i_Ag_Q[1]))
            M_Q_hi = M_gm_Q + g_err_Q - s4_lo - s2e_lo - s2b_lo - s1b_lo
            ok_box = M_Q_hi < Z0
        if ok_box:
            continue

        req(depth < 22, f"{tag}: B0 box failed at depth {depth}: M_hi={M_hi} >= 0")
        widths = [
            (ig[1] - ig[0]) * F(6, 1),
            (iCp[1] - iCp[0]) * F(3, 1),
            (iF[1] - iF[0]) * F(4, 1),
            (ih[1] - ih[0]) * F(6, 1),
            (irho[1] - irho[0]) * F(4, 1),
        ]
        k_best = 0
        for idx_w in range(1, 5):
            if widths[idx_w] > widths[k_best]:
                k_best = idx_w
        boxes = [ig, iCp, iF, ih, irho]
        lo_c, hi_c = boxes[k_best]
        mid_c = fdiv(lo_c + hi_c, Z2)
        for sub_iv in ((lo_c, mid_c), (mid_c, hi_c)):
            nb = list(boxes)
            nb[k_best] = sub_iv
            stack.append((nb[3], nb[0], nb[2], nb[1], nb[4], depth + 1))


_F1_CACHE_V1 = {}


def cert_local_F1_ub_v1(q, d_min, xl, xr, tau, EB_min, PB1_min):
    """Exact rational upper bound J_ub on F_1 - q over all x in [xl, xr] and all compatible ell >= 1."""
    c = Z1 - q
    d_lo_x = d_min + xl
    d_hi_x = d_min + xr
    ckey = (q, d_min)
    cached = _F1_CACHE_V1.get(ckey)
    if cached is None or cached[0] < d_hi_x:
        d_cap = max(d_hi_x, d_min + F(60, 100))
        ell_max = Z1
        while max(lj_v1(q, k, ell_max) for k in range(2, 16)) <= d_cap:
            ell_max += F(1, 10)
        ells = [F(100 + 5 * k, 100) for k in range(18)]  # 1.00..1.85 step 0.05
        cur = F(190, 100)
        while cur <= F(250, 100):
            ells.append(cur)
            cur += F(2, 100)
        cur = F(260, 100)
        while cur < ell_max:
            ells.append(cur)
            cur += F(10, 100)
        ells.append(ell_max)
        rows = []
        for i in range(len(ells) - 1):
            ea, eb = ells[i], ells[i + 1]
            d_lo = d_lb_interval(q, ea, eb, d_min)
            c0_hi = min(max(ck_v1(q, k, ea), ck_v1(q, k, eb)) for k in range(2, 8))
            c1_hi = min(
                max(ck_v1(q, k, ea) + hk_v1(q, k, ea), ck_v1(q, k, eb) + hk_v1(q, k, eb))
                for k in range(2, 8)
            )
            qH_hi = min(
                max(q * ea + hk_v1(q, k, ea), q * eb + hk_v1(q, k, eb))
                for k in range(2, 8)
            )
            rows.append((ea, eb, d_lo, c0_hi, c1_hi, qH_hi, q * eb, fdiv(q, ea)))
        cached = (d_cap, rows)
        _F1_CACHE_V1[ckey] = cached

    worst = Z0
    req(d_lo_x + tau > Z0, "Local F1: d + tau <= 0")
    for ea, eb, d_lo, c0_hi, c1_hi, qH_hi, q_eb, qe_hi in cached[1]:
        if d_lo > d_hi_x:
            continue
        s0_hi = min(
            q_eb - EB_min - tau,
            d_hi_x + c0_hi - PB1_min - tau,
            d_hi_x + c0_hi - tau,
            Z2 * d_hi_x + c1_hi - tau,
        )
        if s0_hi <= Z0:
            continue
        sq_hi = min(q_eb - c - tau - PB1_min, d_hi_x + qH_hi - c - tau)
        v12 = fdiv(c * s0_hi, s0_hi + d_lo_x + tau)
        if sq_hi < Z0:
            v13 = fdiv(qe_hi * s0_hi, s0_hi - sq_hi)
        else:
            # Increasing in sq_hi and in qe_hi (since sq_hi/(sq_hi+d+tau) < 1)!
            v13 = qe_hi + fdiv((c - qe_hi) * sq_hi, sq_hi + d_lo_x + tau)
        val = min(v12, v13)
        if val > worst:
            worst = val
    return worst


def verify_local_segment_boxes_v1(
    q, s3, M_glob, delta0, g0, B0, xl, xr, tau, E0, EB_min, PB1_min, tag
):
    """
    Certify Local Proposition 4.2 on x in [xl, xr] with fixed tau <= 0 and exact B0:
      hat_B + (F_2)_+ + (F_3)_+ + sum_{i>=4} (F_i)_+ < delta0
    using our certified monotone (U_ub, C_ub) grid + concave F_4 tangent at E0
    via exact adaptive 2D (y, z) box subdivision (zero-float, zero-sqrt).
    """
    c = Z1 - q
    d_min = s3["d_min"]
    xmax_g = Z1 - d_min
    eps = M_glob - delta0
    grid_rows = s3["grid_rows"]
    U0_4, U1_4, c0_4, G4 = s3["U0_4"], s3["U1_4"], s3["c0_4"], s3["G4"]
    cE4 = fdiv(U1_4, Z2) + Z1
    dE4 = fdiv(U1_4, Z2) - G4

    # 1. Exact upper bound on F_1 - q across x in [xl, xr]
    J_ub = cert_local_F1_ub_v1(q, d_min, xl, xr, tau, EB_min, PB1_min)
    hat_B_ub = (Z1 - g0) * tau + g0 * (Z2 + delta0) + B0 - Z1 + q + J_ub
    room = delta0 - hat_B_ub
    req(room > Z0, f"{tag}: room <= 0 ({room})")

    # 2. Certify j >= 9 impossible and concave F_4 tangent at E0 absorbs ALL 4 <= j <= 8!
    A_j = lambda j: U0_4 + fdiv(U1_4, Z2) * (xmax_g * F(j + 1, 1) + eps) - d_min * F(j - 1, 1) - tau
    req(A_j(9) - cE4 * xl <= Z0, f"{tag}: F_9 could be positive")
    req(F(8, 1) * xmax_g + eps - xl <= s3["e_max_c4"], f"{tag}: local e_8 > e_max_c4")
    req(fdiv(U1_4, Z2) * xmax_g < d_min, f"{tag}: A_j decreasing in j")
    req((fdiv(U1_4, Z2) - G4) * xmax_g > Z0, f"{tag}: D_j increasing in j")
    A4 = A_j(4)
    D4 = (U0_4 - c0_4) + fdiv(U1_4, Z2) * (F(5, 1) * xmax_g + eps) - G4 * (F(4, 1) * xmax_g + eps)
    E3_max = fdiv(A4, cE4)
    req(D4 - dE4 * E3_max > Z0, f"{tag}: D4_min <= 0")
    req(Z0 <= E0 <= E3_max, f"{tag}: E0 out of range")
    den_E0 = D4 - dE4 * E0
    f4_0 = fdiv(q * (A4 - cE4 * E0), den_E0)
    sl_4 = fdiv(q * (cE4 * D4 - dE4 * A4), den_E0 * den_E0)
    req(cE4 * D4 > dE4 * A4, f"{tag}: F4 concave check")
    req(sl_4 > F(32, 100), f"{tag}: sl_4 <= 0.32")
    check_quad_pos_all(
        F(32, 100) * (U1_4 - G4),
        F(32, 100) * (U0_4 - c0_4) - q * U1_4,
        q * (F(3, 1) * d_min + xl + tau - U0_4),
        f"{tag}: F_i <= 0.32*e_i",
    )

    # 3. Unified exact 2D (y, z) box prover for (F_2)_+ + (F_3)_+ + (f4_0 + sl_4*(E0 - E3))_+ < room
    y_max = max(Z0, Z2 * xmax_g + eps - xl)
    z_max = max(Z0, F(3, 1) * xmax_g + eps - xl)
    R2_lo = d_min + xl + tau

    def get_U_ub(e_val):
        u_ub, _ = lookup_grid(grid_rows, e_val)
        if u_ub is not None:
            return u_ub
        return U0_4 + U1_4 * e_val

    def get_C_ub(e_val):
        _, c_ub = lookup_grid(grid_rows, e_val)
        if c_ub is not None:
            return c_ub
        return c0_4 + G4 * e_val

    stack = [(Z0, y_max, Z0, z_max, 0)]
    visited = 0
    max_boxes = 8000
    while stack:
        visited += 1
        req(visited <= max_boxes, f"{tag}: (y,z) box prover exceeded {max_boxes} boxes")
        yl, yr, zl, zr, depth = stack.pop()
        if xl + yl + zl > F(3, 1) * xmax_g + eps:
            continue
        # F_2 upper bound on [yl, yr] x [zl, zr]
        U2 = min(get_U_ub(yr), get_U_ub(zr) + zr - yl)
        C2 = get_C_ub(yr)
        if U2 <= R2_lo:
            f2_ub = Z0
        elif R2_lo > C2:
            f2_ub = fdiv(q * (U2 - R2_lo), U2 - C2)
        else:
            f2_ub = q + fdiv(c * (C2 - R2_lo), d_min + yl + C2)

        # F_3 upper bound on [yl, yr] x [zl, zr]
        e4_ub = max(Z0, F(4, 1) * xmax_g + eps - xl - yl - zl)
        U3 = min(get_U_ub(zr), get_U_ub(e4_ub) + e4_ub - zl)
        C3 = get_C_ub(zr)
        R3_lo = Z2 * d_min + xl + yl + tau
        if U3 <= R3_lo:
            f3_ub = Z0
        elif R3_lo > C3:
            f3_ub = fdiv(q * (U3 - R3_lo), U3 - C3)
        else:
            f3_ub = q + fdiv(c * (C3 - R3_lo), d_min + zl + C3)

        # sum_{i>=4} (F_i)_+ upper bound
        f4_ub = max(Z0, f4_0 + sl_4 * (E0 - xl - yl - zl))
        if f2_ub + f3_ub + f4_ub < room:
            continue
        req(depth < 14, f"{tag}: (y,z) box failed at depth {depth} [{yl},{yr}]x[{zl},{zr}]: {f2_ub+f3_ub+f4_ub} >= {room}")
        if (yr - yl) >= (zr - zl):
            ym = fdiv(yl + yr, Z2)
            stack.append((yl, ym, zl, zr, depth + 1))
            stack.append((ym, yr, zl, zr, depth + 1))
        else:
            zm = fdiv(zl + zr, Z2)
            stack.append((yl, yr, zl, zm, depth + 1))
            stack.append((yl, yr, zm, zr, depth + 1))


def verify_section6_T2_v1(q, s3, s4g, s61):
    c = Z1 - q
    Q = fdiv(q, c)
    L0 = Z1 - Z2 * Q
    d_min = s3["d_min"]
    M_glob = s4g["M_global"]
    xmax_g = Z1 - d_min

    # Step 3: alpha > al_lo
    al_lo = s61["al_lo"]
    b_lo3 = Z1 - al_lo - Q
    c2_3 = Z1 + Z2 * (Z1 - al_lo)
    c3_3 = Z1 - Z2 * al_lo
    req(F(1, 4) * (c2_3 - F(1, 2)) > Q, "T2 Step 3: beta < 0.25")
    a1_3 = c2_3 + Z2 * c3_3
    a2_3 = F(4, 1) + Z2 * c3_3
    req(a1_3 - Z2 * a2_3 * F(1, 4) + F(6, 16) > Z0, "T2 Step 3: cubic deriv")
    req(a1_3 * b_lo3 - a2_3 * (b_lo3 ** 2) + Z2 * (b_lo3 ** 3) > Q, "T2 Step 3: cubic")

    # Step 4: alpha < al_hi
    al_hi = s61["al_hi"]
    req(al_hi * (Z2 - Q - al_hi) > Q, "T2 Step 4: alpha < al_hi")

    # Step 5: b_lo, beta < 0.262, rho > 0.362, h < 0.365, j=3, k=4
    b_lo = Z1 - Q - al_hi
    req(b_lo > F(179, 1000), "T2 Step 5: b_lo")
    req(F(262, 1000) * (F(3, 1) - Z2 * al_hi - Z2 * F(262, 1000)) > Q, "T2 Step 5: beta < 0.262")
    rho_lo5 = Z1 - al_hi - F(262, 1000)
    req(fdiv(Q - b_lo, Z2 * rho_lo5) < F(366, 1000), "T2 Step 5: h < 0.366")
    c_j3 = Z1 + al_lo
    c_r3 = Z2 + F(3, 1) * al_lo
    req(c_j3 + c_r3 * (Z1 - al_hi) - Z2 * c_r3 * F(262, 1000) > Z0, "T2 Step 5: j=3 deriv")
    req(b_lo * (c_j3 + c_r3 * (Z1 - al_hi - b_lo)) > Q, "T2 Step 5: j=3,k=4")

    # Step 8: h >= h_min8_lb, a >= d > d_lo8_lb
    h_min8_lb = s61["h_min8_lb"]
    d_lo8_lb = s61["d_lo8_lb"]
    req(fdiv(L0, Z1 - Q) > h_min8_lb, "T2 Step 8: h_min8")
    req(Z2 - h_min8_lb - fdiv(Q - b_lo, Z2 * Q * h_min8_lb) > d_lo8_lb, "T2 Step 8: d_lo8")

    # Step 10: h > h_lo
    h_cut = s61["h_lo"]
    rho_10 = (Z1 - Q) * (Z1 - h_cut)
    C_10 = h_cut * Q
    LmC_10 = L0 - C_10
    u_10 = fdiv((Z1 - h_cut) * LmC_10, C_10)
    G_fn = lambda x: sum(F(6 - i, 1) * ((Z1 - x) ** i) for i in range(6))
    G5_fn = lambda x: sum(F(5 - i, 1) * ((Z1 - x) ** i) for i in range(5))
    Gu10 = G_fn(u_10)
    G5u10 = G5_fn(u_10)
    m10 = F(95, 1000)
    al10 = Q - m10
    F10a = m10 - d_lo8_lb * LmC_10
    V0a = G5_fn(fdiv(d_lo8_lb * LmC_10, F10a))
    h4_10a = c * (Z2 * rho_10 * (F(7, 1) - h_cut * Gu10) + F(7, 1) * al10 - (F(6, 1) + V0a) * F10a + d_lo8_lb * (L0 * V0a - C_10 * G5u10))
    req(h4_10a > Z2 + M_glob, "T2 Step 10a")
    a10b = Z2 - h_min8_lb - fdiv(F(3, 1) * Q - Z1 - m10, Z2 * Q * h_min8_lb)
    req(fdiv(Z1, Z2 * Q * h_cut) > F(5, 1), "T2 Step 10b slope")
    m_max10 = Q - al_lo
    req(F(5, 1) * LmC_10 < Z1, "T2 Step 10b F mono")
    F10b = m_max10 - LmC_10 * (a10b + F(5, 1) * (m_max10 - m10))
    V0b = G5_fn(fdiv(a10b * LmC_10, F10b))
    h4_10b = c * (Z2 * rho_10 * (F(7, 1) - h_cut * Gu10) + F(7, 1) * al_lo - (F(6, 1) + V0b) * F10b + a10b * (L0 * V0b - C_10 * G5u10))
    req(h4_10b > Z2 + M_glob, "T2 Step 10b")

    # Step 11: h < h_hi
    h_hi = s61["h_hi"]
    for ep in (h_hi, F(366, 1000)):
        C0 = Q * ep
        Z = Z2 * C0 * (Z2 - ep) - (Q - L0)
        req((Q + F(3, 1) * L0 - C0) * Z > Q * (F(3, 1) * C0 - Z2 * L0), "T2 Step 11: h < h_hi")
    req(L0 > F(84, 100) * Q * h_hi, "T2 Step 11: L0 > 0.84*C")
    CpU = fdiv(b_lo, Z2 * Q)
    req(CpU > s61["CpU_lb"], "T2 Step 11: C*dU")

    # Base polynomials in h
    p_C = [Z0, Q]
    p_Z = [L0 - Q, F(4, 1) * Q, F(-2, 1) * Q]
    p_An = p_sub([Z0, Z2 * Q], p_Z)
    p_D0 = [Z1, Z2]
    p_2LmC = [Z2 * L0, -Q]
    p_Ad = p_add(p_mul(p_D0, p_2LmC), [Z0, Z2 * L0])
    p_Sn = p_add([Q], p_scale(p_Z, Z2))
    p_Sd = [Q - L0, F(5, 1) * Q]
    p_B0 = p_add(p_scale(p_Ad, Z2), p_An)
    p_T0 = p_add([Z0, Z0, Z2 * Q], p_Z)
    p_k0 = [F(3, 1) * L0, F(-4, 1) * Q]
    p_T0m2k0 = p_sub(p_T0, p_scale(p_k0, Z2))

    h_subs = s61["h_subintervals"]
    req(h_subs[0]["hl"] == h_cut and h_subs[-1]["hr"] == h_hi, "T2: h_subs endpoints")
    for idx in range(len(h_subs) - 1):
        req(h_subs[idx]["hr"] == h_subs[idx + 1]["hl"], "T2: h_subs contiguous")

    for sub in h_subs:
        hl, hr = sub["hl"], sub["hr"]
        rho_min = sub["rho_min"]
        tag_h = f"h[{hl},{hr}]"
        # Certify rho > rho_min on [hl, hr]
        tL = Z1 - Q - rho_min
        for ep in (hl, hr):
            tC = rho_min * ep
            tZ = Z2 * tC * (Z2 - ep) - (Q - tL)
            req(F(3, 1) * tC - Z2 * tL > Z0, f"{tag_h}: 3*tC-2*tL")
            req((Z1 - Q + Z2 * tL - tC) * tZ > Q * (F(3, 1) * tC - Z2 * tL), f"{tag_h}: rho_min")

        branches = sub["branches"]
        req(branches[0]["a_lo"] == "a0" and branches[-1]["a_hi"] == "A", f"{tag_h}: branch ends")
        for bi in range(len(branches) - 1):
            req(branches[bi]["a_hi"] == branches[bi + 1]["a_lo"], f"{tag_h}: branch contig")

        for br in branches:
            b_tag = f"{tag_h}:{br['tag']}"
            K3 = br["K3"]
            delta0 = br["delta0"]
            g0 = br["g0"]
            g_min = br["g_min"]
            al_hi_b = br["al_hi_b"]
            use_P2 = br["use_P2"]
            ks = br["ks"]
            req(Z0 <= ks <= F(15, 1), f"{b_tag}: ks out of [0, 15]")
            x0_tan = br["x0_tan"]
            f0, f1 = br["f_line"]
            extra_f = br["extra_f"]
            x_min = br["x_min"]
            C_xi = br["C_xi"]

            # K3=4 requires a_lo to be a rational >= a0 (so a_bar = a) and L0 > Q*hr (so U > 0)
            if K3 == 4:
                req(isinstance(br["a_lo"], Fraction), f"{b_tag}: K3=4 requires explicit a_lo >= a0")
                req(L0 > Q * hr, f"{b_tag}: K3=4 requires L0 > Q*hr so U > 0")

            (k0_t, k1_t), (m0_t, m1_t) = certify_K_tangents_v1(x0_tan, K3, b_tag)
            prd_lo = fdiv(Z1, Z2 * hr) - (Z2 - hr)
            a_lo_sub = Z2 - hl - fdiv(Q - b_lo, Z2 * Q * hl)
            if isinstance(br["a_lo"], Fraction):
                a_lo_sub = max(a_lo_sub, br["a_lo"])
            req(prd_lo + a_lo_sub > Z0, f"{b_tag}: prd_lo + a_lo_sub <= 0")
            dW_lo = min(prd_lo, a_lo_sub * (Z1 + hl))
            neg_Gp_hr = sum(F(i * (6 - i), 1) * ((Z1 - hr) ** (i - 1)) for i in range(1, 6))
            R_hl = sum((Z1 - hl) ** i for i in range(7))
            if K3 == 5:
                K1_lo_sub = m0_t - m1_t * F(16, 100)
                deriv_11 = -Z2 * R_hl + (Z2 * neg_Gp_hr - m1_t) * CpU + F(18, 1) * dW_lo + F(15, 1) * a_lo_sub + hr * min(Z0, K1_lo_sub)
            else:
                # K3=4: U > 0 certified by L0 > Q*hr => K1_4(U) >= -12!
                deriv_11 = -Z2 * R_hl + (Z2 * neg_Gp_hr - m1_t) * CpU + F(15, 1) * dW_lo + F(15, 1) * a_lo_sub + hr * F(-12, 1)
            K_xi = deriv_11 * c
            req(K_xi >= F(3, 1), f"{b_tag}: K_xi = {K_xi} < 3")
            # Local Prop 4.2 requires (1 - g0)*K_xi > C_xi and K_xi >= 1 (for coupled-xi w4_lo)!
            req((Z1 - g0) * K_xi > C_xi, f"{b_tag}: (1-g0)*K_xi <= C_xi")

            def ep_polys(ep):
                if ep == "a0":
                    return p_Sn, p_Sd, p_sub(p_mul([-L0, F(3, 1) * Q], p_Sn), p_mul(p_Z, p_Sd))
                if ep == "A":
                    return p_An, p_Ad, p_scale(p_An, L0)
                p_4CpQ = [Q, F(4, 1) * Q]
                p_2CpQ = [Q, Z2 * Q]
                p_w = p_scale(p_4CpQ, F(ep.denominator, 1))
                p_p = p_scale(p_4CpQ, F(ep.numerator, 1))
                check_poly_pos(p_sub(p_scale(p_Sd, F(ep.numerator, 1)), p_scale(p_Sn, F(ep.denominator, 1))), hl, hr, f"{b_tag} a_c>a0")
                check_poly_pos(p_sub(p_scale(p_An, F(ep.denominator, 1)), p_scale(p_Ad, F(ep.numerator, 1))), hl, hr, f"{b_tag} a_c<A")
                p_QpZ = p_add([Q], p_Z)
                p_Qp2Z = p_add([Q], p_scale(p_Z, Z2))
                p_LmC = [L0, -Q]
                fn1 = p_scale(p_sub(p_mul(p_QpZ, p_4CpQ), p_mul(p_2CpQ, p_Qp2Z)), F(ep.denominator, 1))
                fn2 = p_scale(p_mul(p_2CpQ, p_LmC), F(ep.numerator, 1))
                return p_p, p_w, p_sub(fn1, fn2)

            # Concavity / exact quadratic convexity deficit of B(a) and U-monotonicity
            a_hi_ub = Z1 - extra_f
            if use_P2:
                req(p_eval(p_T0m2k0, hl) > F(90, 1000), f"{b_tag}: P2 T0-2k0")
                check_poly_pos(p_sub(p_scale(p_Ad, F(85, 100)), p_An), hl, hr, f"{b_tag}: A<0.85")
                nu_lo = fdiv(p_eval(p_T0m2k0, hl), Q * hr * (F(285, 100) ** 2))
            else:
                nu_lo = F(3, 2) - fdiv(L0, Q * hl)
            if F(70, 1) * nu_lo > m1_t:
                quad_pen = Z0
            else:
                # Exact quadratic convexity deficit: B''(a)/2 = C*nu*(m1 - 70*nu) <= Q*hr*m1^2/280,
                # so on [a_lo, a_hi] (width <= a_hi_ub - a_lo), min_a B(a) >= min_ends B - (1/4)*(Q*hr*m1^2/280)*w^2.
                req(isinstance(br["a_lo"], Fraction), f"{b_tag}: convex quad_pen requires explicit a_lo")
                req(a_hi_ub >= br["a_lo"], f"{b_tag}: a_hi_ub < a_lo")
                w_a = a_hi_ub - br["a_lo"]
                quad_pen = fdiv(Q * hr * m1_t * m1_t * w_a * w_a, F(1120, 1))
            req(Z2 * neg_Gp_hr - m1_t - Z2 * ks > Z0, f"{b_tag}: U-mono")

            # Step 13: Verify B(a) > (2 + delta0)*(1 + Q) + quad_pen at both endpoints
            target_J = (Z2 + delta0) * (Z1 + Q) + quad_pen
            c_Q_J = F(18, 1) * Q if K3 == 5 else F(15, 1) * Q
            c_M_J = F(-4, 1) if K3 == 5 else F(-1, 1)
            c_F_J = F(-18, 1) if K3 == 5 else F(-15, 1)
            for end_spec in (br["a_lo"], br["a_hi"]):
                p_p, p_w, p_Fn = ep_polys(end_spec)
                p_Mn = p_sub(p_mul(p_An, p_w), p_mul([Z0, Z2 * L0], p_p))
                if use_P2:
                    t1 = p_mul(p_add(p_mul(p_T0, p_Ad), p_mul(p_k0, p_An)), p_mul(p_B0, p_w))
                    t2 = p_mul(p_T0m2k0, p_mul(p_sub(p_mul(p_An, p_w), p_mul(p_Ad, p_p)), p_Ad))
                    p_X = p_add(t1, t2)
                    p_Y = p_mul(p_C, p_mul(p_mul(p_B0, p_B0), p_w))
                else:
                    p_X = p_add(p_mul(p_T0, p_w), p_mul([Z2 * L0, F(-3, 1) * Q], p_p))
                    p_Y = p_scale(p_mul(p_C, p_w), Z2)
                check_poly_pos(p_X, hl, hr, f"{b_tag} X>0 ({end_spec})")
                check_poly_pos(p_sub(p_Y, p_X), hl, hr, f"{b_tag} X<Y ({end_spec})")
                p_D1 = p_add(p_sub(p_Fn, p_scale(p_p, L0)), p_add(p_mul(p_T0, p_w), p_mul([Z2 * L0, F(-3, 1) * Q], p_p)))
                p_Y2 = p_mul(p_Y, p_Y)
                p_XY = p_mul(p_X, p_Y)
                p_X2 = p_mul(p_X, p_X)
                p_KXY = p_add(p_scale(p_Y2, k0_t), p_add(p_scale(p_XY, k1_t), p_scale(p_X2, F(35, 1))))
                part1 = p_add(
                    p_scale(p_mul(p_D0, p_w), c_Q_J - target_J),
                    p_add(
                        p_scale(p_Mn, c_M_J),
                        p_mul(p_add(p_scale(p_Fn, c_F_J), p_add(p_scale(p_p, F(15, 1) * L0), p_scale(p_D1, ks))), p_D0),
                    ),
                )
                part2 = p_add(
                    p_scale(p_mul(p_w, p_KXY), Z2),
                    p_add(
                        p_mul(p_p, p_mul(p_add(p_scale(p_Y, m0_t), p_scale(p_X, m1_t)), p_Y)),
                        p_scale(p_mul(p_w, p_XY), Z2 * ks),
                    ),
                )
                p_Pstar = p_sub(p_mul(part1, p_Y2), p_mul(p_mul(p_C, p_D0), part2))
                check_poly_pos(p_Pstar, hl, hr, f"{b_tag} P_*>0 ({end_spec})")

            # Step 14a: g < g0 using a <= a_hi
            p_p_hi, p_w_hi, _ = ep_polys(br["a_hi"])
            p_g_diff = p_sub(
                p_scale(p_add(p_mul(p_Z, p_w_hi), p_mul(p_2LmC, p_p_hi)), g0),
                p_mul([Z0, Z0, Z2 * Q], p_p_hi),
            )
            check_poly_pos(p_g_diff, hl, hr, f"{b_tag} g<g0")

            # Step 14b: F <= f(h) = f0 - f1*h
            p_fh = [f0, -f1]
            p_p_lo, p_w_lo, p_Fn_lo = ep_polys(br["a_lo"])
            check_poly_pos(p_sub(p_mul(p_fh, p_w_lo), p_Fn_lo), hl, hr, f"{b_tag} Fe(a_lo)<f(h)")
            if Q * hr >= L0:
                _, p_w_hi2, p_Fn_hi2 = ep_polys(br["a_hi"])
                check_poly_pos(p_sub(p_mul(p_fh, p_w_hi2), p_Fn_hi2), hl, hr, f"{b_tag} Fe(a_hi)<f(h)")

            # Step 14c: a_hi <= 1 - extra_f (and a_hi_ub = 1 - extra_f)
            check_poly_pos(p_sub(p_scale(p_w_hi, Z1 - extra_f), p_p_hi), hl, hr, f"{b_tag} a_hi <= 1-extra_f")
            a_hi_ub = Z1 - extra_f

            # Step 14d: Certify branch al_hi_b and g_min using exact a >= a_lo_eff!
            # Note a >= d_0(h) >= a_lo_sub = 2 - hl - (Q - b_lo)/(2*Q*hl) for ALL a (Step 8/11),
            # since d/dh d_0(h) = -1 + (Q - b_lo)/(2*Q*h^2) > 0 on [hl, hr].
            req(Q - b_lo > Z2 * Q * hr * hr, f"{b_tag}: d0(h) mono")
            req(Z2 * L0 - Q * hr > Z0, f"{b_tag}: 2*L0 - Q*hr <= 0")
            a_lo_eff = br["a_lo"] if isinstance(br["a_lo"], Fraction) else a_lo_sub
            req(a_lo_eff > Z0, f"{b_tag}: a_lo_eff <= 0")
            req(al_hi_b >= min(al_hi, Q - a_lo_eff * (Z2 * L0 - Q * hr)), f"{b_tag}: al_hi_b too small")
            den_gmin = al_hi_b - a_lo_eff * L0
            req(den_gmin > Z0, f"{b_tag}: den_gmin <= 0")
            g_min_cert = max(hl, fdiv(rho_min * hl * a_lo_eff, den_gmin))
            req(g_min <= g_min_cert, f"{b_tag}: g_min > certified bound")
            req(g_min <= g0, f"{b_tag}: g_min > g0")

            # Step 14e: Coupled-xi w4_lo = 3 + delta0 - q -> exact contrapositive x_min!
            w4_lo = F(3, 1) + delta0 - q
            verify_w_upper_at_d(q, d_min, d_min + x_min, w4_lo - F(1, 100000), f"{b_tag} exact x_min")
            req(x_min > Z0, f"{b_tag}: x_min <= 0")

            # Sharpened PB1_min and EB_min (2 in D_5 and 3 in D_5), valid for ALL a >= a_lo_eff
            C_hi = Q * hr
            C_lo = rho_min * hl
            F_hi_br = f0 - f1 * hl
            beta_lo_b = max(b_lo, L0 + a_lo_eff * (Z2 * L0 - C_hi))
            F_lo_b = max(al_lo * beta_lo_b, a_lo_eff * L0)
            PB1_2 = c * (beta_lo_b - C_hi + max(Z0, F_lo_b - C_hi * a_hi_ub))
            PB1_3 = c * max(C_lo, beta_lo_b - F_hi_br + Z2 * C_lo * (Z1 - a_hi_ub))
            PB1_min = min(PB1_2, PB1_3)
            EB_2 = c * (Z2 * beta_lo_b - C_hi + F_lo_b + Z2 * max(Z0, F_lo_b - C_hi * a_hi_ub))
            EB_3 = c * max(beta_lo_b + F(3, 1) * C_lo, Z2 * beta_lo_b - F_hi_br + C_lo * (F(5, 1) - F(3, 1) * a_hi_ub))
            EB_min = min(EB_2, EB_3)
            req(PB1_min > Z0 and EB_min > Z0, f"{b_tag}: PB1/EB <= 0")

            # Step 14f: Certify x_segments covering [x_min, xmax_l]
            xmax_l = xmax_g + (M_glob - delta0)
            segs = br["x_segments"]
            req(len(segs) >= 1 and segs[0][0] <= x_min and segs[-1][1] >= xmax_l, f"{b_tag}: x_segs endpoints")
            for si in range(len(segs) - 1):
                req(segs[si][1] == segs[si + 1][0], f"{b_tag}: x_segs contiguous")

            certified_B0 = {}
            for s_idx, (xl_s, xr_s, tau_s, B0_s, E0_s) in enumerate(segs):
                req(tau_s <= Z0 and xl_s < xr_s, f"{b_tag} seg{s_idx}: bad tau/x")
                key_t = (tau_s, B0_s)
                if key_t not in certified_B0:
                    verify_B0_box_v1(
                        Q, hl, hr, g_min, g0, al_lo, al_hi_b, F_lo_b, f0, f1,
                        a_hi_ub, extra_f, rho_min, delta0, tau_s, B0_s, C_xi,
                        f"{b_tag} B0(tau={tau_s})"
                    )
                    certified_B0[key_t] = True
                verify_local_segment_boxes_v1(
                    q, s3, M_glob, delta0, g0, B0_s, max(xl_s, x_min), min(xr_s, xmax_l),
                    tau_s, E0_s, EB_min, PB1_min, f"{b_tag} seg{s_idx}"
                )


def load_cert_v1(path):
    with open(path, "r", encoding="utf-8") as fh:
        raw = json.load(fh)
    req(isinstance(raw, dict) and raw.get("schema") == "c104a-poset-balance-v1", "bad schema")
    q = parse_rat(raw["q"], "q")
    req(q > F(3, 10) and q < F(1, 3), "q out of range")

    rs3 = raw["sec3"]
    s3 = {k: parse_rat(rs3[k], f"sec3.{k}") for k in [
        "d_min", "eta", "a_w", "a_ell", "b_ell", "vartheta", "mu_slope",
        "U0_g", "U1_g", "c0_g", "G2_g", "e_max_g",
        "U0_4", "U1_4", "c0_4", "G4", "e_max_w4", "e_max_c4",
    ]}
    s3["grid_rows"] = [
        (parse_rat(r[0], "grid.e"), parse_rat(r[1], "grid.U"), parse_rat(r[2], "grid.C"))
        for r in rs3["grid_rows"]
    ]

    rs4g = raw["sec4_global"]
    s4g = {k: parse_rat(rs4g[k], f"sec4g.{k}") for k in [
        "tau_global", "M_global", "C_le21", "C100_230", "E0_g",
    ]}
    s4g["B_pieces"] = [
        (parse_rat(p[0], "Bp.xl"), parse_rat(p[1], "Bp.xr"), parse_rat(p[2], "Bp.b0"), parse_rat(p[3], "Bp.b1"))
        for p in rs4g["B_pieces"]
    ]

    rs5 = raw["sec5"]
    s5 = {"c_H": parse_rat(rs5["c_H"], "s5.c_H"), "r_n2": parse_rat(rs5["r_n2"], "s5.r_n2")}

    rs62 = raw["sec6_l5"]
    s62 = {k: parse_rat(rs62[k], f"s62.{k}") for k in ["b_cut", "u_max", "r_s"]}

    rs7 = raw["sec7"]
    s7 = {"C0_lat": parse_rat(rs7["C0_lat"], "s7.C0"), "C1_lat": parse_rat(rs7["C1_lat"], "s7.C1")}

    rs61 = raw["sec6_T2"]
    s61 = {k: parse_rat(rs61[k], f"s61.{k}") for k in [
        "al_lo", "al_hi", "h_lo", "h_hi", "h_min8_lb", "d_lo8_lb", "CpU_lb",
    ]}
    h_subs = []
    for sub in rs61["h_subintervals"]:
        brs = []
        for br in sub["branches"]:
            a_lo = br["a_lo"] if br["a_lo"] == "a0" else parse_rat(br["a_lo"], "br.a_lo")
            a_hi = br["a_hi"] if br["a_hi"] == "A" else parse_rat(br["a_hi"], "br.a_hi")
            req(isinstance(br["use_P2"], bool), "br.use_P2 bool")
            brs.append({
                "tag": str(br["tag"]),
                "a_lo": a_lo,
                "a_hi": a_hi,
                "K3": parse_int(br["K3"], "br.K3"),
                "use_P2": br["use_P2"],
                "ks": parse_rat(br["ks"], "br.ks"),
                "x0_tan": parse_rat(br["x0_tan"], "br.x0_tan"),
                "delta0": parse_rat(br["delta0"], "br.delta0"),
                "g0": parse_rat(br["g0"], "br.g0"),
                "g_min": parse_rat(br["g_min"], "br.g_min"),
                "al_hi_b": parse_rat(br["al_hi_b"], "br.al_hi_b"),
                "f_line": (parse_rat(br["f_line"][0], "br.f0"), parse_rat(br["f_line"][1], "br.f1")),
                "extra_f": parse_rat(br["extra_f"], "br.extra_f"),
                "x_min": parse_rat(br["x_min"], "br.x_min"),
                "C_xi": parse_rat(br["C_xi"], "br.C_xi"),
                "x_segments": [
                    (
                        parse_rat(sg[0], "sg.xl"), parse_rat(sg[1], "sg.xr"),
                        parse_rat(sg[2], "sg.tau"), parse_rat(sg[3], "sg.B0"),
                        parse_rat(sg[4], "sg.E0"),
                    )
                    for sg in br["x_segments"]
                ],
            })
        h_subs.append({
            "hl": parse_rat(sub["hl"], "sub.hl"),
            "hr": parse_rat(sub["hr"], "sub.hr"),
            "rho_min": parse_rat(sub["rho_min"], "sub.rho_min"),
            "branches": brs,
        })
    s61["h_subintervals"] = h_subs
    return raw.get("label", "unknown"), q, s3, s4g, s5, s62, s7, s61


def main():
    t0 = time.monotonic()
    cert_path = sys.argv[1] if len(sys.argv) > 1 else "c104a_certificate.json"
    label, q, s3, s4g, s5, s62, s7, s61 = load_cert_v1(cert_path)
    verify_section3_v1(q, s3)
    verify_section4_global_v1(q, s3, s4g)
    verify_section5_v1(q, s3, s4g, s5)
    verify_section6_l5_v1(q, s3, s4g, s62)
    verify_section7_v1(q, s3, s4g, s5, s7)
    verify_section6_T2_v1(q, s3, s4g, s61)
    elapsed = time.monotonic() - t0
    print(f"V1_PASS | label={label} | q={q.numerator}/{q.denominator} | M_global<{s4g['M_global']} | h_subs={len(s61['h_subintervals'])} | branches={sum(len(s['branches']) for s in s61['h_subintervals'])} | time={elapsed:.2f}s")


if __name__ == "__main__":
    main()
