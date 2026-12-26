#!/usr/bin/env python3
"""
Independent Verifier V2 (100% PURE INTEGER arithmetic, NO fractions import,
NO math import, zero-float, zero-ast.Div, zero-assert) for the exact rational
lower bound on constant 104a (balance constant of finite posets, 1/3-2/3 conjecture).

Uses completely independent exact-integer (num, den) representation, Euclidean GCD,
exact Bernstein-basis polynomial positivity on [l, r], and independent interval
verification with zero shared helper function names outside main().

Runs strictly under: python -B -O -I -S verify_c104a_v2.py [certificate.json]
"""

import json
import sys
import time


class V2AuditError(Exception):
    pass


def must(ok, reason):
    if not ok:
        raise V2AuditError(reason)


def euclid_gcd(a, b):
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def qmake(n, d=1):
    must(d != 0, "zero denominator")
    if d < 0:
        n = -n
        d = -d
    if n == 0:
        return (0, 1)
    g = euclid_gcd(n, d)
    return (n // g, d // g)


Q0 = (0, 1)
Q1 = (1, 1)
Q2 = (2, 1)


def qneg(a):
    return (-a[0], a[1])


def qadd(a, b):
    return qmake(a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def qsub(a, b):
    return qmake(a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def qmul(a, b):
    if a[0] == 0 or b[0] == 0:
        return Q0
    return qmake(a[0] * b[0], a[1] * b[1])


def qdiv(a, b):
    must(b[0] != 0, "rational division by zero")
    return qmake(a[0] * b[1], a[1] * b[0])


def qpow(a, k):
    must(k >= 0, "negative integer power")
    res = Q1
    base = a
    e = k
    while e > 0:
        if e & 1:
            res = qmul(res, base)
        e >>= 1
        if e:
            base = qmul(base, base)
    return res


def qcmp(a, b):
    lhs = a[0] * b[1]
    rhs = b[0] * a[1]
    if lhs < rhs:
        return -1
    if lhs > rhs:
        return 1
    return 0


def qlt(a, b):
    return a[0] * b[1] < b[0] * a[1]


def qle(a, b):
    return a[0] * b[1] <= b[0] * a[1]


def qgt(a, b):
    return a[0] * b[1] > b[0] * a[1]


def qge(a, b):
    return a[0] * b[1] >= b[0] * a[1]


def qeq(a, b):
    return a[0] * b[1] == b[0] * a[1]


def qmin(a, b):
    return a if qle(a, b) else b


def qmax(a, b):
    return a if qge(a, b) else b


def qstr(a):
    return f"{a[0]}/{a[1]}"


def read_qpair(obj, tag):
    must(isinstance(obj, list) and len(obj) == 2, f"{tag}: pair expected")
    n, d = obj[0], obj[1]
    must(
        isinstance(n, int) and not isinstance(n, bool)
        and isinstance(d, int) and not isinstance(d, bool)
        and d > 0,
        f"{tag}: bad pair",
    )
    return qmake(n, d)


def read_strict_int(obj, tag):
    must(isinstance(obj, int) and not isinstance(obj, bool), f"{tag}: int expected")
    return obj


def floor_isqrt(n):
    must(n >= 0, "negative sqrt")
    if n == 0:
        return 0
    r = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        nxt = (r + n // r) >> 1
        if nxt >= r:
            return r
        r = nxt


def qsqrt_lb(x, prec=1000000):
    must(qgt(x, Q0), "qsqrt_lb requires positive input")
    k = floor_isqrt((x[0] * prec * prec) // x[1])
    s = qmake(k, prec)
    must(qgt(s, Q0) and qle(qmul(s, s), x), "qsqrt_lb internal check")
    return s


def euler_upper_int(terms=16):
    # Independent higher-order Taylor sum for e upper bound
    acc = Q0
    fact = 1
    for k in range(terms):
        if k > 0:
            fact *= k
        acc = qadd(acc, qmake(1, fact))
    rem = qmake(terms, fact * terms * (terms - 1))
    return qadd(acc, rem)


def ln_gt1_int(x, terms=14):
    # Independent 14-term atanh series for ln(x), x > 1
    must(qgt(x, Q1), "ln_gt1 requires x > 1")
    z = qdiv(qsub(x, Q1), qadd(x, Q1))
    z2 = qmul(z, z)
    acc = Q0
    zp = z
    for k in range(terms):
        acc = qadd(acc, qdiv(zp, (2 * k + 1, 1)))
        zp = qmul(zp, z2)
    lo = qmul(Q2, acc)
    hi = qadd(lo, qdiv(qmul(Q2, zp), qmul((2 * terms + 1, 1), qsub(Q1, z2))))
    return lo, hi


# Exact polynomial operations over pure-integer rational tuples
def poly_trim(p):
    out = list(p)
    while len(out) > 1 and out[-1][0] == 0:
        out.pop()
    return out


def poly_sum(a, b):
    n = max(len(a), len(b))
    out = [Q0] * n
    for i, v in enumerate(a):
        out[i] = qadd(out[i], v)
    for i, v in enumerate(b):
        out[i] = qadd(out[i], v)
    return poly_trim(out)


def poly_diff(a, b):
    return poly_sum(a, [qneg(v) for v in b])


def poly_prod(a, b):
    out = [Q0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u[0] == 0:
            continue
        for j, v in enumerate(b):
            if v[0] == 0:
                continue
            out[i + j] = qadd(out[i + j], qmul(u, v))
    return poly_trim(out)


def poly_smul(a, s):
    if s[0] == 0:
        return [Q0]
    return [qmul(v, s) for v in a]


def poly_at(a, x):
    acc = Q0
    for c in reversed(a):
        acc = qadd(qmul(acc, x), c)
    return acc


def choose_int(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(k):
        num *= n - i
        den *= i + 1
    return num // den


def bernstein_coeffs_on_iv(poly, l, r):
    """
    Independent Bernstein-basis expansion of P(x) on [l, r]:
      P(l + t*(r - l)) = sum_{k=0}^n b_k * C(n, k) * t^k * (1 - t)^{n - k}.
    If min_k b_k > 0, then P(x) > 0 for all x in [l, r].
    First expand Q(t) = P(l + t*w) where w = r - l, then convert power basis
    to Bernstein basis via b_k = sum_{j=0}^k q_j * C(k, j) / C(n, j).
    """
    n = len(poly) - 1
    w = qsub(r, l)
    # Power basis Q(t) = sum_{m=0}^n q_m t^m = sum_{i=0}^n p_i (l + w*t)^i
    q_pow = [Q0] * (n + 1)
    for i, pi in enumerate(poly):
        if pi[0] == 0:
            continue
        for j in range(i + 1):
            term = qmul(pi, qmul((choose_int(i, j), 1), qmul(qpow(l, i - j), qpow(w, j))))
            q_pow[j] = qadd(q_pow[j], term)
    # Convert Q(t) to Bernstein coefficients b_0..b_n
    b = [Q0] * (n + 1)
    for k in range(n + 1):
        acc = Q0
        for j in range(k + 1):
            if q_pow[j][0] == 0:
                continue
            ratio = qmake(choose_int(k, j), choose_int(n, j))
            acc = qadd(acc, qmul(q_pow[j], ratio))
        b[k] = acc
    return b


def assert_poly_pos_bern(poly, l, r, tag):
    must(qle(l, r), f"{tag}: l > r")
    if qeq(l, r):
        must(qgt(poly_at(poly, l), Q0), f"{tag}: point <= 0")
        return
    bs = bernstein_coeffs_on_iv(poly, l, r)
    for bk in bs:
        must(qgt(bk, Q0), f"{tag}: Bernstein coeff <= 0 on [{qstr(l)}, {qstr(r)}]")


def assert_quad_pos_R(A, B, C, tag):
    must(qgt(A, Q0), f"{tag}: A <= 0")
    disc = qsub(qmul(B, B), qmul((4, 1), qmul(A, C)))
    must(qlt(disc, Q0), f"{tag}: disc >= 0")


# Pure-integer interval arithmetic
def ziv_add(a, b):
    return (qadd(a[0], b[0]), qadd(a[1], b[1]))


def ziv_sub(a, b):
    return (qsub(a[0], b[1]), qsub(a[1], b[0]))


def ziv_mul(a, b):
    p0 = qmul(a[0], b[0])
    p1 = qmul(a[0], b[1])
    p2 = qmul(a[1], b[0])
    p3 = qmul(a[1], b[1])
    lo = qmin(qmin(p0, p1), qmin(p2, p3))
    hi = qmax(qmax(p0, p1), qmax(p2, p3))
    return (lo, hi)


def ziv_div(a, b):
    must(qgt(b[0], Q0), "ziv_div non-positive denominator")
    return ziv_mul(a, (qdiv(Q1, b[1]), qdiv(Q1, b[0])))


def ziv_pos(a):
    return (qmax(Q0, a[0]), qmax(Q0, a[1]))


def ck_z(q, k, ell):
    R = qadd(Q1, qdiv(Q1, ell))
    t1 = qsub(qadd(qmul(q, ell), q), Q1)
    t2 = qsub(qdiv(qmul((k, 1), q), ell), (k, 1))
    t3 = qmul(qmul(q, ell), qpow(R, k))
    return qadd(qadd(t1, t2), t3)


def hk_z(q, k, ell):
    return qadd(qsub(ck_z(q, k, ell), qmul(q, ell)), qdiv(qmul((k - 1, 1), q), qmul(ell, ell)))


def lj_z(q, j, ell):
    return qsub((j, 1), qmul(qmul(q, ell), qpow(qadd(Q1, qdiv(Q1, ell)), j)))


def l0_z(q, ell):
    return qsub((5, 2), qmul(q, qadd(qadd(ell, (5, 2)), qdiv(Q2, ell))))


def d_lb_iv_z(q, ea, eb, d_min):
    best = d_min
    for k in range(2, 15):
        v = qmin(lj_z(q, k, ea), lj_z(q, k, eb))
        if qgt(v, best):
            best = v
    if qle(eb, Q2):
        v0 = qmin(l0_z(q, ea), l0_z(q, eb))
        if qgt(v0, best):
            best = v0
    return best


_W_MEMO_Z = {}


def cert_w_ub_at_d_z(q, d_min, d_val, w_ub, tag):
    c = qsub(Q1, q)
    ckey = (q, d_min)
    cached = _W_MEMO_Z.get(ckey)
    if cached is None or qlt(cached[0], d_val):
        d_cap = qmax(d_val, qadd(d_min, (35, 100)))
        ell_max = Q1
        while True:
            mx = lj_z(q, 2, ell_max)
            for k in range(3, 16):
                v = lj_z(q, k, ell_max)
                if qgt(v, mx):
                    mx = v
            if qgt(mx, d_cap):
                break
            ell_max = qadd(ell_max, (1, 10))
        grid = [qmake(100 + 2 * k, 100) for k in range(51)]
        cur = Q2
        while qlt(cur, ell_max):
            step_e = (1, 100) if qlt(cur, (3, 1)) else (1, 25)
            cur = qadd(cur, step_e)
            grid.append(qmin(cur, ell_max))
        etas = [
            (11, 100), (12, 100), (13, 100), (14, 100), (15, 100), (16, 100),
            (18, 100), (20, 100), (23, 100), (27, 100), (32, 100), (38, 100),
        ]
        rows = []
        for i in range(len(grid) - 1):
            ea, eb = grid[i], grid[i + 1]
            d_lo = d_lb_iv_z(q, ea, eb, d_min)
            best_ic = {}
            if qle(eb, Q2):
                for eta in etas:
                    theta = qsub(Q1, eta)
                    for iv in range(11):
                        v = qmake(iv, 20)
                        chi = qsub((5, 2), v)
                        half_m_v = qsub((1, 2), v)
                        c_coeff = qdiv(qadd(half_m_v, qdiv(qmul(v, v), Q2)), Q2)
                        pa = qsub(qadd(qadd(ea, Q2), qadd(qdiv(Q1, ea), qmul(half_m_v, qadd(Q1, qdiv(Q1, ea))))), eta)
                        pb = qsub(qadd(qadd(eb, Q2), qadd(qdiv(Q1, eb), qmul(half_m_v, qadd(Q1, qdiv(Q1, eb))))), eta)
                        if qlt(pa, c_coeff) or qlt(pb, c_coeff):
                            continue
                        num_hi = qmax(qadd(qmul(q, pa), qmul(c, c_coeff)), qadd(qmul(q, pb), qmul(c, c_coeff)))
                        a_lb = qsub(qsub(chi, qdiv(eta, Q2)), qdiv(num_hi, theta))
                        ic = qdiv(qneg(a_lb), eta)
                        if eta not in best_ic or qlt(ic, best_ic[eta]):
                            best_ic[eta] = ic
            Ra = qadd(Q1, qdiv(Q1, ea))
            Rb = qadd(Q1, qdiv(Q1, eb))
            for j in range(2, 11):
                Rja = qpow(Ra, j)
                Rjb = qpow(Rb, j)
                t1 = qmax(qmul(ea, Rja), qmul(eb, Rjb))
                t3a = qdiv(Rja, qadd(ea, Q1))
                t3b = qdiv(Rjb, qadd(eb, Q1))
                for iv in range(11):
                    v = qmake(iv, 10)
                    hv = qdiv(qmul(v, v), Q2)
                    if qle(v, (1, 2)):
                        Ga = qadd(qmul(qsub(qadd(ea, (1, 2)), v), Rja), qmul(hv, t3a))
                        Gb = qadd(qmul(qsub(qadd(eb, (1, 2)), v), Rjb), qmul(hv, t3b))
                        G_hi = qmax(Ga, Gb)
                    else:
                        G_hi = qadd(qadd(t1, qmul(qsub((1, 2), v), Rjb)), qmul(hv, t3a))
                    chi = qsub(qadd((j, 1), (1, 2)), v)
                    for eta in etas:
                        theta = qsub(Q1, eta)
                        ic = qadd(
                            qadd(qdiv(qsub(qmul(q, G_hi), chi), eta), qdiv(qmul(q, qsub(G_hi, Q1)), theta)),
                            (1, 2),
                        )
                        if eta not in best_ic or qlt(ic, best_ic[eta]):
                            best_ic[eta] = ic
            w_lines = [(qdiv(Q1, eta), best_ic[eta]) for eta in etas if eta in best_ic]
            rows.append((ea, eb, d_lo, w_lines))
        cached = (d_cap, rows)
        _W_MEMO_Z[ckey] = cached
    for ea, eb, d_lo, w_lines in cached[1]:
        if qgt(d_lo, d_val):
            continue
        ok = False
        for sl, ic in w_lines:
            if qle(qadd(qmul(sl, d_val), ic), w_ub):
                ok = True
                break
        must(ok, f"{tag}: w_ub failed on [{qstr(ea)}, {qstr(eb)}]")


def cert_grid_z(q, d_min, grid_rows, tag):
    c = qsub(Q1, q)
    must(len(grid_rows) >= 20, f"{tag}: grid too coarse")
    max_d = qadd(d_min, grid_rows[-1][0])
    ell_max = Q1
    while True:
        mx = lj_z(q, 2, ell_max)
        for k in range(3, 16):
            v = lj_z(q, k, ell_max)
            if qgt(v, mx):
                mx = v
        if qgt(mx, max_d):
            break
        ell_max = qadd(ell_max, (1, 10))
    ell_pts = [qmake(100 + 2 * k, 100) for k in range(51)]
    cur = Q2
    while qlt(cur, ell_max):
        step_e = (1, 50) if qlt(cur, (35, 10)) else (1, 25)
        cur = qadd(cur, step_e)
        ell_pts.append(qmin(cur, ell_max))
    etas = [
        (11, 100), (12, 100), (13, 100), (14, 100), (15, 100), (16, 100),
        (18, 100), (20, 100), (23, 100), (27, 100), (32, 100), (38, 100),
    ]
    nus = [Q0, (1, 5), (1, 3), (1, 2), (3, 4), Q1]

    ell_info = []
    for i in range(len(ell_pts) - 1):
        ea, eb = ell_pts[i], ell_pts[i + 1]
        d_lo = d_lb_iv_z(q, ea, eb, d_min)
        c_nu = []
        for nu in nus:
            best_m = None
            for k in range(2, 14):
                ma = qadd(ck_z(q, k, ea), qmul(nu, hk_z(q, k, ea)))
                mb = qadd(ck_z(q, k, eb), qmul(nu, hk_z(q, k, eb)))
                mh = qmax(ma, mb)
                if best_m is None or qlt(mh, best_m):
                    best_m = mh
            c_nu.append((nu, best_m))
        best_ic = {}
        if qle(eb, Q2):
            for eta in etas:
                theta = qsub(Q1, eta)
                for iv in range(11):
                    v = qmake(iv, 20)
                    chi = qsub((5, 2), v)
                    half_m_v = qsub((1, 2), v)
                    c_coeff = qdiv(qadd(half_m_v, qdiv(qmul(v, v), Q2)), Q2)
                    pa = qsub(qadd(qadd(ea, Q2), qadd(qdiv(Q1, ea), qmul(half_m_v, qadd(Q1, qdiv(Q1, ea))))), eta)
                    pb = qsub(qadd(qadd(eb, Q2), qadd(qdiv(Q1, eb), qmul(half_m_v, qadd(Q1, qdiv(Q1, eb))))), eta)
                    if qlt(pa, c_coeff) or qlt(pb, c_coeff):
                        continue
                    num_hi = qmax(qadd(qmul(q, pa), qmul(c, c_coeff)), qadd(qmul(q, pb), qmul(c, c_coeff)))
                    a_lb = qsub(qsub(chi, qdiv(eta, Q2)), qdiv(num_hi, theta))
                    ic = qdiv(qneg(a_lb), eta)
                    if eta not in best_ic or qlt(ic, best_ic[eta]):
                        best_ic[eta] = ic
        Ra = qadd(Q1, qdiv(Q1, ea))
        Rb = qadd(Q1, qdiv(Q1, eb))
        for j in range(2, 11):
            Rja = qpow(Ra, j)
            Rjb = qpow(Rb, j)
            t1 = qmax(qmul(ea, Rja), qmul(eb, Rjb))
            t3a = qdiv(Rja, qadd(ea, Q1))
            t3b = qdiv(Rjb, qadd(eb, Q1))
            for iv in range(11):
                v = qmake(iv, 10)
                hv = qdiv(qmul(v, v), Q2)
                if qle(v, (1, 2)):
                    Ga = qadd(qmul(qsub(qadd(ea, (1, 2)), v), Rja), qmul(hv, t3a))
                    Gb = qadd(qmul(qsub(qadd(eb, (1, 2)), v), Rjb), qmul(hv, t3b))
                    G_hi = qmax(Ga, Gb)
                else:
                    G_hi = qadd(qadd(t1, qmul(qsub((1, 2), v), Rjb)), qmul(hv, t3a))
                chi = qsub(qadd((j, 1), (1, 2)), v)
                for eta in etas:
                    theta = qsub(Q1, eta)
                    ic = qadd(
                        qadd(qdiv(qsub(qmul(q, G_hi), chi), eta), qdiv(qmul(q, qsub(G_hi, Q1)), theta)),
                        (1, 2),
                    )
                    if eta not in best_ic or qlt(ic, best_ic[eta]):
                        best_ic[eta] = ic
        u_lines = [(qdiv(qsub(Q1, eta), eta), best_ic[eta]) for eta in etas if eta in best_ic]
        ell_info.append((ea, eb, d_lo, c_nu, u_lines))

    prev_e = Q0
    for e_hi, u_ub, c_ub in grid_rows:
        must(qgt(e_hi, prev_e), f"{tag}: grid e not increasing")
        prev_e = e_hi
        d_hi = qadd(d_min, e_hi)
        for ea, eb, d_lo, c_nu, u_lines in ell_info:
            if qgt(d_lo, d_hi):
                continue
            ok_c = False
            for nu, m_hi in c_nu:
                if qle(qadd(qmul(qadd(Q1, nu), d_hi), m_hi), c_ub):
                    ok_c = True
                    break
            must(ok_c, f"{tag}: C_ub failed at e={qstr(e_hi)}")
            ok_u = False
            for sl, ic in u_lines:
                if qle(qadd(qmul(sl, d_hi), ic), u_ub):
                    ok_u = True
                    break
            must(ok_u, f"{tag}: U_ub failed at e={qstr(e_hi)}")


def cert_w_line_z(q, d_min, U0, U1, e_max, tag):
    c = qsub(Q1, q)
    iw = qadd(d_min, U0)
    sw = qadd(U1, Q1)
    d_max = qadd(d_min, e_max)
    ell_max = Q1
    while True:
        mx = lj_z(q, 2, ell_max)
        for k in range(3, 16):
            v = lj_z(q, k, ell_max)
            if qgt(v, mx):
                mx = v
        if qgt(mx, d_max):
            break
        ell_max = qadd(ell_max, (1, 10))
    grid = [qmake(100 + k, 100) for k in range(101)]
    step_hi = (1, 50) if qle(e_max, (5, 10)) else (1, 25)
    cur = Q2
    while qlt(cur, ell_max):
        cur = qadd(cur, step_hi)
        grid.append(qmin(cur, ell_max))
    inv_sw = qdiv(Q1, sw)
    etas = [inv_sw, qadd(inv_sw, (1, 100)), (1, 5), (11, 50), (1, 4), (3, 10), (7, 20), (2, 5)]
    for i in range(len(grid) - 1):
        ea, eb = grid[i], grid[i + 1]
        d_lo = d_lb_iv_z(q, ea, eb, d_min)
        if qgt(d_lo, d_max):
            continue
        rhs_lo = qadd(iw, qmul(sw, qsub(d_lo, d_min)))
        rhs_hi = qadd(iw, qmul(sw, qsub(d_max, d_min)))
        ok = False
        if qle(eb, Q2):
            for eta in etas:
                theta = qsub(Q1, eta)
                for iv in range(11):
                    v = qmake(iv, 20)
                    chi = qsub((5, 2), v)
                    half_m_v = qsub((1, 2), v)
                    c_coeff = qdiv(qadd(half_m_v, qdiv(qmul(v, v), Q2)), Q2)
                    pa = qsub(qadd(qadd(ea, Q2), qadd(qdiv(Q1, ea), qmul(half_m_v, qadd(Q1, qdiv(Q1, ea))))), eta)
                    pb = qsub(qadd(qadd(eb, Q2), qadd(qdiv(Q1, eb), qmul(half_m_v, qadd(Q1, qdiv(Q1, eb))))), eta)
                    if qlt(pa, c_coeff) or qlt(pb, c_coeff):
                        continue
                    num_hi = qmax(qadd(qmul(q, pa), qmul(c, c_coeff)), qadd(qmul(q, pb), qmul(c, c_coeff)))
                    a_lb = qsub(qsub(chi, qdiv(eta, Q2)), qdiv(num_hi, theta))
                    if qle(qdiv(qsub(d_lo, a_lb), eta), rhs_lo) and qle(qdiv(qsub(d_max, a_lb), eta), rhs_hi):
                        ok = True
                        break
                if ok:
                    break
        if ok:
            continue
        Ra = qadd(Q1, qdiv(Q1, ea))
        Rb = qadd(Q1, qdiv(Q1, eb))
        for eta in etas:
            if qge(eta, Q1):
                continue
            theta = qsub(Q1, eta)
            for j in range(2, 10):
                Rja = qpow(Ra, j)
                Rjb = qpow(Rb, j)
                t1 = qmax(qmul(ea, Rja), qmul(eb, Rjb))
                t3 = qdiv(Rja, qadd(ea, Q1))
                for iv in range(11):
                    v = qmake(iv, 10)
                    t2 = qmul(qsub((1, 2), v), Rja if qle(v, (1, 2)) else Rjb)
                    G_hi = qadd(qadd(t1, t2), qmul(qdiv(qmul(v, v), Q2), t3))
                    chi = qsub(qadd((j, 1), (1, 2)), v)
                    w_lo = qadd(qadd(qdiv(qadd(qsub(d_lo, chi), qmul(q, G_hi)), eta), qdiv(qmul(q, qsub(G_hi, Q1)), theta)), (1, 2))
                    w_hi = qadd(qadd(qdiv(qadd(qsub(d_max, chi), qmul(q, G_hi)), eta), qdiv(qmul(q, qsub(G_hi, Q1)), theta)), (1, 2))
                    if qle(w_lo, rhs_lo) and qle(w_hi, rhs_hi):
                        ok = True
                        break
                if ok:
                    break
            if ok:
                break
        must(ok, f"{tag}: w-line failed on [{qstr(ea)}, {qstr(eb)}]")


def cert_C_line_z(q, d_min, c0, g_sl, e_max, tag):
    d_max = qadd(d_min, e_max)
    ell_max = Q1
    while True:
        mx = lj_z(q, 2, ell_max)
        for k in range(3, 16):
            v = lj_z(q, k, ell_max)
            if qgt(v, mx):
                mx = v
        if qgt(mx, d_max):
            break
        ell_max = qadd(ell_max, (1, 10))
    n_steps = 140
    step = qdiv(qsub(ell_max, Q1), (n_steps, 1))
    nus = [Q0, (1, 5), (1, 4), (3, 10), (34, 100), (2, 5), (1, 2), (3, 5), Q1]
    for i in range(n_steps):
        ea = qadd(Q1, qmul((i, 1), step))
        eb = qadd(ea, step)
        d_lo = d_lb_iv_z(q, ea, eb, d_min)
        if qgt(d_lo, d_max):
            continue
        rhs_lo = qadd(c0, qmul(g_sl, qsub(d_lo, d_min)))
        rhs_hi = qadd(c0, qmul(g_sl, qsub(d_max, d_min)))
        ok = False
        for k in range(2, 14):
            for nu in nus:
                mh = qmax(qadd(ck_z(q, k, ea), qmul(nu, hk_z(q, k, ea))), qadd(ck_z(q, k, eb), qmul(nu, hk_z(q, k, eb))))
                if qle(qadd(qmul(qadd(Q1, nu), d_lo), mh), rhs_lo) and qle(qadd(qmul(qadd(Q1, nu), d_max), mh), rhs_hi):
                    ok = True
                    break
            if ok:
                break
        must(ok, f"{tag}: C-line failed on [{qstr(ea)}, {qstr(eb)}]")


def grid_fetch_z(grid_rows, e_val):
    for e_hi, u_ub, c_ub in grid_rows:
        if qle(e_val, e_hi):
            return u_ub, c_ub
    return None, None


def chk_sec3_z(q, s3):
    c = qsub(Q1, q)
    d_min = s3["d_min"]
    eta = s3["eta"]
    theta = qsub(Q1, eta)
    a_w = s3["a_w"]
    a_ell = s3["a_ell"]
    b_ell = s3["b_ell"]

    must(qge(qsub((5, 2), qmul((11, 2), q)), d_min), "S3: L0(1)")
    must(qge(qsub(Q2, qmul((4, 1), q)), qadd(a_ell, b_ell)), "S3: L2(1)")
    lam_lo, _ = ln_gt1_int(qdiv(Q1, q))
    must(qgt(lam_lo, qadd(Q1, b_ell)), "S3: ln(1/q)")
    E2_ub = qdiv(qsub(Q2, a_ell), qadd(Q1, b_ell))
    must(qle(q, qdiv(Q1, qpow(qadd(Q1, qdiv(Q1, E2_ub)), 2))), "S3: j=2 vertex")
    must(qge(qadd(a_ell, qmul(Q2, b_ell)), d_min), "S3: a_ell+2b_ell")

    must(qlt(qmul(q, euler_upper_int(16)), theta), "S3: q*e")
    v = (1, 20)
    chi = (49, 20)
    b2_c = qdiv(qpow(qsub(Q1, v), 2), (4, 1))
    for ell in (Q1, (37, 25)):
        R = qadd(Q1, qdiv(Q1, ell))
        pt = qsub(qadd(qadd(ell, Q2), qadd(qdiv(Q1, ell), qmul((9, 20), R))), eta)
        must(qgt(pt, b2_c), "S3: Case1 mono")
        val = qsub(qsub(chi, qdiv(eta, Q2)), qdiv(qadd(qmul(q, pt), qmul(c, b2_c)), theta))
        must(qgt(val, a_w), "S3: Case1")
    _, r_hi = ln_gt1_int((62, 37), terms=14)
    must(qlt(r_hi, (51623, 100000)), "S3: r_hi")
    must(qgt(qdiv(Q1, r_hi), (1937, 1000)), "S3: 1/r_hi")
    must(qlt((4, 27), qpow((385, 1000), 2)), "S3: 2/(3sqrt3)")
    beta0 = qdiv(r_hi, Q2)
    must(qlt(qdiv(qmul(beta0, beta0), (10, 1)), (7, 1000)), "S3: sinh")
    sinh_err = qdiv(qmul(qdiv((385, 1000), Q2), qdiv(qmul(beta0, beta0), (6, 1))), qsub(Q1, (7, 1000)))
    val2 = qsub(qsub(qsub(qdiv(Q1, r_hi), (37, 25)), qmul(eta, qsub((1, 2), qdiv(q, theta)))), sinh_err)
    must(qgt(val2, a_w), "S3: Case2")

    cert_w_line_z(q, d_min, s3["U0_g"], s3["U1_g"], s3["e_max_g"], "S3 glob w")
    cert_C_line_z(q, d_min, s3["c0_g"], s3["G2_g"], s3["e_max_g"], "S3 glob C")
    cert_w_line_z(q, d_min, s3["U0_4"], s3["U1_4"], s3["e_max_w4"], "S3 j4 w")
    cert_C_line_z(q, d_min, s3["c0_4"], s3["G4"], s3["e_max_c4"], "S3 j4 C")
    cert_grid_z(q, d_min, s3["grid_rows"], "S3 grid")

    vartheta = s3["vartheta"]
    mu_slope = s3["mu_slope"]
    must(qgt(qdiv(qpow(qsub(Q1, vartheta), 2), Q2), mu_slope), "S3: mu_slope")
    log_vq_lo, _ = ln_gt1_int(qdiv(vartheta, q), terms=14)
    must(qgt(log_vq_lo, vartheta), "S3: log(v/q)")
    for mu0, ell0, tgt in [((4, 1), (7, 5), (40, 100)), ((5, 1), (33, 20), (44, 100)), ((6, 1), Q2, (454, 1000))]:
        val = qsub(qadd(qmul(qsub(qdiv(qmul(c, c), Q2), mu_slope), mu0), qdiv(c, Q2)), qmul(q, ell0))
        must(qgt(val, tgt), "S3: Prop3.2 j=0")
    coeff_ie = qadd(qdiv(vartheta, (12, 1)), (1, 8))
    must(qlt(qmul(q, qadd(Q1, qdiv(Q1, (33, 20)))), vartheta), "S3: U1(1.65)")
    must(qgt(qmul(q, qpow((4, 3), 2)), vartheta), "S3: U2(3)")
    rows_mu = [
        ((4, 1), (7, 5), None, q, (5, 100), (10, 100)),
        ((5, 1), (33, 20), (5, 2), (428, 1000), (1175, 10000), (6, 100)),
        ((5, 1), (5, 2), None, (364, 1000), (8, 100), (6, 100)),
        ((6, 1), Q2, (9, 4), (442, 1000), (152, 1000), (46, 1000)),
        ((6, 1), (9, 4), (5, 2), (429, 1000), (1455, 10000), (46, 1000)),
        ((6, 1), (5, 2), (3, 1), (408, 1000), (133, 1000), (46, 1000)),
        ((6, 1), (3, 1), None, (383, 1000), (11, 100), (46, 1000)),
    ]
    for mu0, ell_l, ell_r, v_lo, zeta, brk_ub in rows_mu:
        if ell_r is not None:
            must(qge(qmul(q, qadd(Q1, qdiv(Q1, ell_r))), v_lo), "S3: v_lo r")
        elif qgt(ell_l, (7, 5)):
            must(qge(qdiv(vartheta, qadd(Q1, qdiv(Q1, ell_l))), v_lo), "S3: v_lo l")
        else:
            must(qge(q, v_lo), "S3: v_lo q")
        rhs1 = qsub(qadd(qmul(mu0, qmul(v_lo, v_lo)), qdiv(qmul(Q2, qadd(ell_l, (1, 2))), qmul((3, 1), qadd(ell_l, Q1)))), (1, 2))
        z8 = qmul((8, 1), zeta)
        must(qle(z8, rhs1) and qle(z8, ell_l), "S3: 8*zeta")
        must(qgt(qmul(coeff_ie, ell_l), qmul(Q2, zeta)), "S3: brk mono")
        brk = qsub(qdiv(coeff_ie, ell_l), qdiv(zeta, qmul(ell_l, ell_l)))
        must(qlt(brk, brk_ub), "S3: brk ub")


def chk_sec4g_z(q, s3, s4g):
    c = qsub(Q1, q)
    d_min = s3["d_min"]
    xmax = qsub(Q1, d_min)
    tau = s4g["tau_global"]
    M_glob = s4g["M_global"]

    must(qle(qmul(Q2, xmax), s3["e_max_g"]), "S4G: 2*xmax")
    must(qle(qmul((4, 1), xmax), s3["e_max_w4"]), "S4G: 4*xmax")
    must(qle(qmul((7, 1), xmax), s3["e_max_c4"]), "S4G: 7*xmax")
    must(qgt(lj_z(q, 4, (230, 100)), Q1), "S4G: L4(2.30)")
    must(qgt(qadd(s3["a_ell"], qmul((3, 1), s3["b_ell"])), Q1), "S4G: a+3b")

    pieces = s4g["B_pieces"]
    must(len(pieces) >= 2 and qeq(pieces[0][0], Q0) and qeq(pieces[-1][1], xmax), "S4G: B_pieces ends")
    for idx in range(len(pieces) - 1):
        must(qeq(pieces[idx][1], pieces[idx + 1][0]), "S4G: B_pieces contig")
    for xl, xr, b0, b1 in pieces:
        must(qlt(xl, xr) and qgt(qadd(b0, qmul(b1, xl)), tau), "S4G: B_piece > tau")

    C_le21 = s4g["C_le21"]
    for l, r, k in [(Q1, (8, 5), 2), ((8, 5), (21, 10), 3)]:
        must(qle(ck_z(q, k, l), C_le21) and qle(ck_z(q, k, r), C_le21), "S4G: C_le21")
    must(qle(qadd(d_min, C_le21), tau), "S4G: d+C_le21")
    for xl, xr, b0, b1 in pieces:
        dpt = qadd(d_min, tau)
        bmt = qsub(b0, tau)
        p_subB = [qmul(bmt, dpt), qsub(qadd(qmul(Q2, bmt), qmul(b1, dpt)), Q1), qmul(Q2, b1)]
        assert_poly_pos_bern(p_subB, xl, xr, "S4G SubB")

    x_lo_21 = qsub(lj_z(q, 4, (21, 10)), d_min)
    C100_230 = s4g["C100_230"]
    must(
        qle(qadd(ck_z(q, 3, (21, 10)), hk_z(q, 3, (21, 10))), C100_230)
        and qle(qadd(ck_z(q, 3, (230, 100)), hk_z(q, 3, (230, 100))), C100_230),
        "S4G: C100_230",
    )
    for xl, xr, b0, b1 in pieces:
        seg_l = qmax(xl, x_lo_21)
        if qgt(seg_l, xr):
            continue
        subB = qadd(tau, qdiv(qsub(qadd(Q2, C100_230), tau), qadd(qmul((3, 1), qadd(d_min, seg_l)), C100_230)))
        must(qlt(subB, qadd(b0, qmul(b1, seg_l))), "S4G SubB [2.1,2.3]")

    ell_grid = [qmake(100 + 2 * k, 100) for k in range(66)]
    for i in range(len(ell_grid) - 1):
        ea, eb = ell_grid[i], ell_grid[i + 1]
        d1_lo = d_lb_iv_z(q, ea, eb, d_min)
        x_lo = qmax(Q0, qsub(d1_lo, d_min))
        if qgt(x_lo, xmax):
            continue
        c0_hi = qmin(qmax(ck_z(q, 2, ea), ck_z(q, 2, eb)), qmax(ck_z(q, 3, ea), ck_z(q, 3, eb)))
        c1_hi = qmin(
            qmax(qadd(ck_z(q, 2, ea), hk_z(q, 2, ea)), qadd(ck_z(q, 2, eb), hk_z(q, 2, eb))),
            qmax(qadd(ck_z(q, 3, ea), hk_z(q, 3, ea)), qadd(ck_z(q, 3, eb), hk_z(q, 3, eb))),
        )
        qH_hi = qmin(
            qmax(qadd(qmul(q, ea), hk_z(q, 2, ea)), qadd(qmul(q, eb), hk_z(q, 2, eb))),
            qmax(qadd(qmul(q, ea), hk_z(q, 3, ea)), qadd(qmul(q, eb), hk_z(q, 3, eb))),
        )
        A_i = qadd(qmul(tau, qsub(Q1, qdiv(Q1, eb))), q)

        def seg_pass(b0, b1, sl, sr, a_s, b_s, use_410):
            xk = qdiv(qneg(a_s), b_s)
            if qle(sl, xk) and qgt(A_i, qadd(b0, qmul(b1, sl))):
                return False
            ql = qmax(sl, xk)
            if qle(ql, sr):
                if not use_410:
                    den = [qadd(qadd(d_min, tau), a_s), qadd(Q1, b_s)]
                    ns = c
                else:
                    K10 = qsub(qsub(qadd(c, tau), d_min), qH_hi)
                    if qge(sr, K10):
                        return False
                    den = [qadd(a_s, K10), qsub(b_s, Q1)]
                    ns = qdiv(q, ea)
                if qle(poly_at(den, ql), Q0) or qle(poly_at(den, sr), Q0):
                    return False
                pex = poly_diff(poly_prod([qsub(b0, A_i), b1], den), poly_smul([a_s, b_s], ns))
                if qeq(ql, sr):
                    return qgt(poly_at(pex, ql), Q0)
                bs = bernstein_coeffs_on_iv(pex, ql, sr)
                for bk in bs:
                    if qle(bk, Q0):
                        return False
            return True

        a0_s = qsub(qadd(d_min, c0_hi), tau)
        a1_s = qsub(qadd(qmul(Q2, d_min), c1_hi), tau)
        for xl, xr, b0, b1 in pieces:
            sl = qmax(x_lo, xl)
            if qgt(sl, xr):
                continue
            ok = (
                seg_pass(b0, b1, sl, xr, a0_s, Q1, False)
                or seg_pass(b0, b1, sl, xr, a1_s, Q2, False)
                or seg_pass(b0, b1, sl, xr, a0_s, Q1, True)
                or seg_pass(b0, b1, sl, xr, a1_s, Q2, True)
            )
            must(ok, f"S4G: B_* failed on [{qstr(ea)}, {qstr(eb)}]")

    U0_4, U1_4, c0_4, G4 = s3["U0_4"], s3["U1_4"], s3["c0_4"], s3["G4"]
    grid_rows = s3["grid_rows"]
    half_U14 = qdiv(U1_4, Q2)
    cE4 = qadd(half_U14, Q1)
    dE4 = qsub(half_U14, G4)
    must(qgt(dE4, Q0), "S4G: dE4")
    def Aj_g(j):
        return qsub(qsub(qadd(U0_4, qmul(qmul(half_U14, xmax), (j + 1, 1))), qmul(d_min, (j - 1, 1))), tau)
    must(qle(Aj_g(8), Q0), "S4G: A8")
    must(qlt(qmul(half_U14, xmax), d_min), "S4G: Aj dec")
    must(qgt(qmul(dE4, xmax), Q0), "S4G: Dj inc")
    A4 = Aj_g(4)
    D4 = qsub(qadd(qsub(U0_4, c0_4), qmul(qmul((5, 2), U1_4), xmax)), qmul(qmul((4, 1), G4), xmax))
    E3_max = qdiv(A4, cE4)
    must(qgt(qsub(D4, qmul(dE4, E3_max)), Q0), "S4G: D4_min")
    E0 = s4g["E0_g"]
    must(qle(Q0, E0) and qle(E0, E3_max), "S4G: E0 range")
    den_E0 = qsub(D4, qmul(dE4, E0))
    f4_0 = qdiv(qmul(q, qsub(A4, qmul(cE4, E0))), den_E0)
    num_sl = qsub(qmul(cE4, D4), qmul(dE4, A4))
    must(qgt(num_sl, Q0), "S4G: F4 concave")
    sl_4 = qdiv(qmul(q, num_sl), qmul(den_E0, den_E0))
    must(qgt(sl_4, (32, 100)), "S4G: sl_4 > 0.32")
    assert_quad_pos_R(
        qmul((32, 100), qsub(U1_4, G4)),
        qsub(qmul((32, 100), qsub(U0_4, c0_4)), qmul(q, U1_4)),
        qmul(q, qsub(qadd(qmul((3, 1), d_min), tau), U0_4)),
        "S4G: Fi<=0.32ei",
    )

    def g_U(ev):
        u, _ = grid_fetch_z(grid_rows, ev)
        return u if u is not None else qadd(U0_4, qmul(U1_4, ev))

    def g_C(ev):
        _, cv = grid_fetch_z(grid_rows, ev)
        return cv if cv is not None else qadd(c0_4, qmul(G4, ev))

    x2m = qmul(Q2, xmax)
    x3m = qmul((3, 1), xmax)
    x4m = qmul((4, 1), xmax)
    for p_idx, (pxl, pxr, b0, b1) in enumerate(pieces):
        stack = [(pxl, pxr, Q0, x2m, Q0, x3m, 0)]
        vis = 0
        while stack:
            vis += 1
            must(vis <= 8000, f"S4G p{p_idx}: box cap")
            xl, xr, yl, yr, zl, zr, depth = stack.pop()
            if qgt(qadd(xl, yl), x2m) or qgt(qadd(qadd(xl, yl), zl), x3m):
                continue
            B_ub = qmax(qadd(b0, qmul(b1, xl)), qadd(b0, qmul(b1, xr)))
            R2_lo = qadd(qadd(d_min, xl), tau)
            U2 = qmin(g_U(yr), qadd(g_U(zr), qsub(zr, yl)))
            C2 = g_C(yr)
            if qle(U2, R2_lo):
                f2_ub = Q0
            elif qgt(R2_lo, C2):
                f2_ub = qdiv(qmul(q, qsub(U2, R2_lo)), qsub(U2, C2))
            else:
                f2_ub = qadd(q, qdiv(qmul(c, qsub(C2, R2_lo)), qadd(qadd(d_min, yl), C2)))
            e4_ub = qmax(Q0, qsub(x4m, qadd(qadd(xl, yl), zl)))
            U3 = qmin(g_U(zr), qadd(g_U(e4_ub), qsub(e4_ub, zl)))
            C3 = g_C(zr)
            R3_lo = qadd(qadd(qadd(qmul(Q2, d_min), xl), yl), tau)
            if qle(U3, R3_lo):
                f3_ub = Q0
            elif qgt(R3_lo, C3):
                f3_ub = qdiv(qmul(q, qsub(U3, R3_lo)), qsub(U3, C3))
            else:
                f3_ub = qadd(q, qdiv(qmul(c, qsub(C3, R3_lo)), qadd(qadd(d_min, zl), C3)))
            f4_ub = qmax(Q0, qadd(f4_0, qmul(sl_4, qsub(E0, qadd(qadd(xl, yl), zl)))))
            if qlt(qadd(qadd(B_ub, f2_ub), qadd(f3_ub, f4_ub)), M_glob):
                continue
            must(depth < 20, f"S4G p{p_idx}: depth fail")
            w0 = qmul(qsub(xr, xl), (4, 1))
            w1 = qsub(yr, yl)
            w2 = qsub(zr, zl)
            if qge(w0, w1) and qge(w0, w2):
                xm = qdiv(qadd(xl, xr), Q2)
                stack.append((xl, xm, yl, yr, zl, zr, depth + 1))
                stack.append((xm, xr, yl, yr, zl, zr, depth + 1))
            elif qge(w1, w2):
                ym = qdiv(qadd(yl, yr), Q2)
                stack.append((xl, xr, yl, ym, zl, zr, depth + 1))
                stack.append((xl, xr, ym, yr, zl, zr, depth + 1))
            else:
                zm = qdiv(qadd(zl, zr), Q2)
                stack.append((xl, xr, yl, yr, zl, zm, depth + 1))
                stack.append((xl, xr, yl, yr, zm, zr, depth + 1))


def chk_sec5_z(q, s3, s4g, s5):
    c = qsub(Q1, q)
    d_min = s3["d_min"]
    eta = s3["eta"]
    a_w = s3["a_w"]
    mu_slope = s3["mu_slope"]
    M_glob = s4g["M_global"]
    n2_c = qsub(qdiv(qmul(c, c), Q2), qmul(q, q))
    c_half = qdiv(c, Q2)
    q_half = qdiv(q, Q2)
    must(qlt(q, qadd((1, 3), (1, 1500000))), "S5: BC12.4")
    c_H = s5["c_H"]
    must(qgt(qsub(n2_c, qmul(c_H, qmul(q, q))), Q0), "S5: L5.1 (1)")
    must(qge(qsub(qsub(qadd(n2_c, mu_slope), qmul(c_H, qmul(q, q))), qmul(c_H, q)), Q0), "S5: L5.1 (2)")
    const_n4 = qadd(c_half, (454, 1000))
    kappa_n4 = qmul(qadd(Q1, c_H), q_half)

    h3_c1 = qadd(qadd(qadd(Q2, q), qdiv(qmul(Q2, n2_c), q)), qadd(c_half, q_half))
    must(qlt(qpow(qsub(Q1, (168, 1000)), 2), c), "S5: C1 p3")
    mu3_c1 = qmake(1000, 168)
    must(qgt(mu3_c1, (5, 1)), "S5: C1 mu3")
    must(qgt(qadd(qadd(h3_c1, qmul(mu_slope, mu3_c1)), (44, 100)), qadd((4, 1), M_glob)), "S5: C1")

    def H0(z):
        return qsub((4, 1), qdiv(qmul((6, 1), q), qadd(Q1, z)))
    r_n2 = s5["r_n2"]
    must(qgt(qdiv(n2_c, qmul(q, q)), r_n2), "S5: C2 r_n2")
    def S_fn(z):
        h0z = H0(z)
        return qadd(qadd(h0z, c_half), qmul(r_n2, qsub(h0z, qdiv(q, z))))
    z0 = qmake(1000, 6065)
    must(qlt(qsub(qmul((6, 1), q), qdiv(n2_c, qmul(z0, z0))), Q0), "S5: C2a mono")
    must(qgt(qadd(qadd(qadd(H0(z0), c_half), qdiv(n2_c, z0)), qadd((454, 1000), qdiv(mu_slope, z0))), qadd((4, 1), M_glob)), "S5: C2a")
    must(qgt(qmul(r_n2, q), mu_slope), "S5: C2b mono")
    must(qgt(qadd(S_fn(z0), qadd((454, 1000), qdiv(mu_slope, z0))), qadd((4, 1), M_glob)), "S5: C2b")
    z1 = (1715, 10000)
    must(qgt(qdiv(Q1, z1), (5, 1)), "S5: C2c mu3")
    must(qgt(qadd(S_fn((1, 6)), qadd((44, 100), qdiv(mu_slope, z1))), qadd((4, 1), M_glob)), "S5: C2c")
    h3_2d = S_fn(z1)
    must(qgt(qadd(qadd(h3_2d, a_w), qmul(eta, h3_2d)), qadd((4, 1), M_glob)), "S5: C2d")

    h2_m4 = qadd(Q2, qdiv(Q1, qsub(qmul(Q2, qadd((4, 1), M_glob)), Q1)))
    H_m4 = qadd(h2_m4, d_min)
    must(qgt(qdiv(qmul(c, qadd(H_m4, q_half)), q), (6, 1)), "S5: C3 m4 mu")
    must(qgt(qadd(qadd(qmul(qadd(Q1, c_H), H_m4), const_n4), kappa_n4), qadd((5, 1), M_glob)), "S5: C3 m4")
    H_m5 = qadd(Q2, qmul(Q2, d_min))
    must(qgt(qdiv(qmul(c, qadd(H_m5, q_half)), q), (6, 1)), "S5: C3 m5 mu")
    must(qgt(qadd(qadd(qmul(qadd(Q1, c_H), H_m5), const_n4), kappa_n4), qadd((6, 1), M_glob)), "S5: C3 m5")
    must(qgt(qmul(qadd(Q1, c_H), d_min), Q1), "S5: C3 ind")


def chk_sec62_z(q, s3, s4g, s62):
    c = qsub(Q1, q)
    d_min = s3["d_min"]
    mu_slope = s3["mu_slope"]
    M_glob = s4g["M_global"]
    n2_c = qsub(qdiv(qmul(c, c), Q2), qmul(q, q))
    b_c = qadd(n2_c, mu_slope)
    b_cut = s62["b_cut"]
    u_max = s62["u_max"]
    r_s = s62["r_s"]

    _, log_1pb_hi = ln_gt1_int(qadd(Q1, b_cut), terms=14)
    log_inv_lo, _ = ln_gt1_int(qdiv(Q1, qsub(Q1, qmul(c, u_max))), terms=14)
    must(qlt(qmul(qdiv(u_max, b_cut), log_1pb_hi), log_inv_lo), "S6.2: L6.4")
    t_lo = qdiv(Q1, qsub(qmul(Q2, qadd(Q2, M_glob)), Q1))
    must(qgt(qmul(c, t_lo), b_cut), "S6.2: r_lo")
    must(qlt(qdiv(qmul(u_max, q), qadd(Q1, qmul(Q2, b_cut))), (1, 6)), "S6.2: 1/b")
    must(qlt(qsub(qdiv(qadd(Q1, qmul(Q2, qmul(c, q))), qmul(Q2, q)), qdiv(b_c, qmul(b_cut, b_cut))), Q0), "S6.2: b-mono")

    def Lam(r):
        return qdiv(qadd(qadd(Q1, r), qmul(b_cut, qadd(Q1, qmul(Q2, qmul(c, r))))), q)
    lam_sl = qdiv(qadd(Q1, qmul(Q2, qmul(c, b_cut))), q)
    must(qlt(qadd((-3, 1), qmul(qadd(n2_c, qdiv(b_c, u_max)), lam_sl)), Q0), "S6.2: r-mono")
    base1 = qadd(qadd(qadd(qsub((4, 1), qmul((6, 1), q)), qmul((3, 1), qsub(q, r_s))), d_min), qadd(c, (454, 1000)))
    base2 = qadd(qadd(qadd((3, 2), r_s), qdiv(c, Q2)), (454, 1000))
    lrs = Lam(r_s)
    tgt = qadd((6, 1), M_glob)
    must(qgt(qadd(base1, qadd(qmul(n2_c, lrs), qdiv(b_c, b_cut))), tgt), "S6.2: 1a")
    must(qgt(qadd(base1, qmul(qadd(n2_c, qdiv(b_c, u_max)), lrs)), tgt), "S6.2: 1b")
    must(qgt(qadd(base2, qadd(qdiv(lrs, Q2), qdiv(b_c, b_cut))), tgt), "S6.2: 2a")
    must(qgt(qadd(base2, qmul(qadd((1, 2), qdiv(b_c, u_max)), lrs)), tgt), "S6.2: 2b")


def chk_sec7_z(q, s3, s4g, s5, s7):
    c = qsub(Q1, q)
    d_min = s3["d_min"]
    mu_slope = s3["mu_slope"]
    M_glob = s4g["M_global"]
    n2_c = qsub(qdiv(qmul(c, c), Q2), qmul(q, q))
    b_c = qadd(n2_c, mu_slope)
    c_H = s5["c_H"]
    const_n4 = qadd(qdiv(c, Q2), (454, 1000))

    t_lo = qdiv(Q1, qsub(qmul(Q2, qadd(Q2, M_glob)), Q1))
    h1_lo = qadd(Q1, t_lo)
    b0_6 = qdiv(Q1, qsub(qmul(Q2, qsub(qadd((6, 1), M_glob), h1_lo)), Q1))
    b0_7 = qdiv(Q1, qsub(qmul(Q2, qsub(qadd((7, 1), M_glob), h1_lo)), Q1))
    def W_fn(r, b0):
        return qdiv(qadd(qadd(Q1, r), qmul(b0, qadd(Q1, qmul(Q2, qmul(c, r))))), q)
    must(qgt(W_fn(qmul(c, t_lo), b0_7), (4, 1)), "S7: W>4")

    f4m6q = qsub((4, 1), qmul((6, 1), q))
    h5_0 = qadd(qadd(qadd(f4m6q, qmul(Q2, d_min)), (40, 100)), qmul(mu_slope, W_fn(q, b0_6)))
    inv_c = qdiv(Q1, c)
    must(qgt(qsub((3, 1), qdiv(qmul(mu_slope, qadd(Q1, qmul(Q2, qmul(c, b0_6)))), q)), inv_c), "S7: L7.1 sl")
    H_71 = qsub(h5_0, qadd(Q1, q))
    must(qgt(qdiv(qmul(c, H_71), q), (6, 1)), "S7: L7.1 mu6")
    must(qgt(qadd(qadd(h5_0, const_n4), qmul(c_H, H_71)), qadd((7, 1), M_glob)), "S7: L7.1")

    X6_0 = qadd(qadd(qadd(qadd(f4m6q, d_min), qdiv(c, Q2)), (40, 100)), qmul(b_c, W_fn(q, b0_6)))
    X6_1 = qsub((3, 1), qdiv(qmul(b_c, qadd(Q1, qmul(Q2, qmul(c, b0_6)))), q))
    X7_0 = qadd(qadd(qadd(f4m6q, qmul((3, 1), d_min)), (40, 100)), qmul(mu_slope, W_fn(q, b0_7)))
    X7_1 = qsub((3, 1), qdiv(qmul(mu_slope, qadd(Q1, qmul(Q2, qmul(c, b0_7)))), q))
    X8_0 = qadd(f4m6q, qmul((5, 1), d_min))
    X8_1 = (3, 1)
    om_max = qmul(q, q)
    must(qgt(qsub(X6_1, inv_c), (55, 100)), "S7: L7.2 X6")
    H_min_all = qsub(qmin(qmin(X6_0, X7_0), X8_0), qadd(Q1, q))
    H_s_all = qsub(qmin(qmin(X6_1, X7_1), X8_1), inv_c)
    must(qgt(H_min_all, (360, 100)) and qgt(H_s_all, (55, 100)), "S7: L7.3 H")

    must(qlt(qmul((76, 100), q), (24, 100)), "S7: L7.3 S4 coeff")
    q_qp = qadd(q, qmul(q, q))
    a_z = H_min_all
    b_z = qadd(qadd(H_s_all, Q1), qmul((76, 100), H_min_all))
    c_z0 = qsub(n2_c, (32, 10000))
    c_z1 = qsub(c, (8, 100))
    must(qgt(qsub(c_z0, qmul(c_z1, om_max)), Q0), "S7: L7.3 cz")
    for gam in (Q0, om_max):
        mu_lo = qadd(
            qadd(qadd(H_min_all, qmul(H_s_all, gam)), qadd(qdiv(c, Q2), qmul((3, 2), gam))),
            qdiv(qmul(qsub(c_z0, qmul(c_z1, gam)), qadd(a_z, qmul(b_z, gam))), q_qp),
        )
        must(qgt(mu_lo, (5, 1)), "S7: L7.3 mu>5")

    must(qlt(qdiv(qadd(qmul(Q2, q), (1, 5)), qsub(Q1, qpow(qadd(q, (1, 5)), 2))), (11, 10)), "S7: L7.3 S5")
    a_v = qmul(mu_slope, qsub(Q1, om_max))
    const_s6 = qsub(qadd(qdiv(c, Q2), (44, 100)), qmul((11, 10), mu_slope))
    C0_lat, C1_lat = s7["C0_lat"], s7["C1_lat"]
    for gam in (Q0, om_max):
        Cg = qsub(C0_lat, qmul(C1_lat, gam))
        must(qge(qsub(n2_c, qmul(c, gam)), qmul(Cg, qmul(q, q))), "S7: S6a")
        must(qge(qsub(qadd(n2_c, a_v), qmul(c, gam)), qmul(Cg, qadd(qmul(q, q), qmul(q, qsub(Q1, gam))))), "S7: S6b")
    for l_val, X0, X1 in [(6, X6_0, X6_1), (7, X7_0, X7_1), (8, X8_0, X8_1)]:
        for om in (Q0, om_max):
            hx = qadd(X0, qmul(X1, om))
            H = qsub(hx, qadd(qadd(Q1, q), qdiv(om, c)))
            b_g0 = qadd(qadd(hx, const_s6), qmul(C0_lat, H))
            b_gom = qadd(qadd(qadd(hx, const_s6), qmul((3, 2), om)), qmul(qsub(C0_lat, qmul(C1_lat, om)), qadd(H, om)))
            must(qgt(qmin(b_g0, b_gom), qadd((l_val + 1, 1), M_glob)), f"S7: P7.4 l={l_val}")
    must(qgt(qmul(d_min, qsub(qadd(Q1, C0_lat), qmul(C1_lat, om_max))), Q1), "S7: P7.4 ind")


def cert_tangents_z(x0, K3, tag):
    x2 = qmul(x0, x0)
    x3 = qmul(x2, x0)
    x4 = qmul(x3, x0)
    x5 = qmul(x4, x0)
    fx0 = qsub(qadd(qmul((-21, 1), x3), qmul((7, 1), x4)), x5)
    fpx0 = qsub(qadd(qmul((-63, 1), x2), qmul((28, 1), x3)), qmul((5, 1), x4))
    k0 = qadd(qadd((21, 1), qsub(fx0, qmul(fpx0, x0))), (1, 1000000))
    k1 = qadd((-35, 1), fpx0)
    pK = [qsub(k0, (21, 1)), qadd(k1, (35, 1)), Q0, (21, 1), (-7, 1), Q1]
    if qgt(x0, Q0):
        assert_poly_pos_bern(pK, Q0, x0, f"{tag} K>G [0,x0]")
    if qlt(x0, Q1):
        assert_poly_pos_bern(pK, x0, Q1, f"{tag} K>G [x0,1]")
    if K3 == 5:
        gx0 = qsub(qadd(qsub(qmul((10, 1), x0), qmul((15, 1), x2)), qmul((9, 1), x3)), qmul(Q2, x4))
        gpx0 = qsub(qadd(qsub((10, 1), qmul((30, 1), x0)), qmul((27, 1), x2)), qmul((8, 1), x3))
        m0 = qadd(qsub(gx0, qmul(gpx0, x0)), (1, 1000000))
        m1 = gpx0
        pK1 = [m0, qsub(m1, (10, 1)), (15, 1), (-9, 1), Q2]
    else:
        must(K3 == 4, f"{tag}: bad K3")
        gx0 = qsub(qadd(qsub(qadd((-12, 1), qmul((28, 1), x0)), qmul((27, 1), x2)), qmul((12, 1), x3)), qmul(Q2, x4))
        gpx0 = qsub(qadd(qsub((28, 1), qmul((54, 1), x0)), qmul((36, 1), x2)), qmul((8, 1), x3))
        m0 = qadd(qsub(gx0, qmul(gpx0, x0)), (1, 1000000))
        m1 = gpx0
        pK1 = [qadd(m0, (12, 1)), qsub(m1, (28, 1)), (27, 1), (-12, 1), Q2]
    if qgt(x0, Q0):
        assert_poly_pos_bern(pK1, Q0, x0, f"{tag} K1>poly [0,x0]")
    if qlt(x0, Q1):
        assert_poly_pos_bern(pK1, x0, Q1, f"{tag} K1>poly [x0,1]")
    return (k0, k1), (m0, m1)


def cert_B0_box_z(
    Q, hl, hr, g_min, g0, al_lo, al_hi_b, F_lo_b, f0, f1, a_hi_ub, extra_f,
    rho_min, delta0, tau, B0, C_xi, tag
):
    must(qlt(g0, (1, 2)), f"{tag}: g0 >= 1/2")
    Y_eff = qsub(qadd(Q2, delta0), tau)
    one_p_Q = qadd(Q1, Q)
    F_hi_top = qsub(f0, qmul(f1, hl))
    must(qge(F_hi_top, F_lo_b), f"{tag}: empty F")
    Cp_top = qmin(qsub(al_hi_b, F_lo_b), qsub(Q, qmul(rho_min, hl)))
    must(qge(Cp_top, Q0) and qge(C_xi, Q0), f"{tag}: Cp_top/C_xi < 0")
    c53 = qadd((5, 1), qmul((3, 1), extra_f))
    c33 = qadd((3, 1), qmul((3, 1), extra_f))

    stack = [((hl, hr), (g_min, g0), (F_lo_b, F_hi_top), (Q0, Cp_top), (rho_min, Q), 0)]
    visited = 0
    while stack:
        visited += 1
        must(visited <= 8000, f"{tag}: B0 box cap")
        ih, ig, iF, iCp, irho, depth = stack.pop()
        if qlt(ig[1], ih[0]):
            continue
        ig = (qmax(ig[0], ih[0]), ig[1])
        if qgt(ig[0], ig[1]):
            continue
        f_ub_b = qsub(f0, qmul(f1, ih[0]))
        iF = (iF[0], qmin(iF[1], f_ub_b))
        if qgt(iF[0], iF[1]):
            continue
        iC = ziv_mul(irho, ih)
        cp_cap = qmin(
            qmin(qsub(al_hi_b, iF[0]), qdiv(qmul(iC[1], a_hi_ub), ig[0])),
            qmin(qdiv(iF[1], ig[0]), qsub(irho[1], iC[0])),
        )
        iCp = (iCp[0], qmin(iCp[1], cp_cap))
        if qgt(iCp[0], iCp[1]):
            continue
        al_lo_n = qmax(al_lo, qadd(iCp[0], iF[0]))
        if qgt(al_lo_n, al_hi_b):
            continue
        al_hi_n = qmin(al_hi_b, qmax(al_lo, qadd(iCp[1], iF[1])))
        ial = (al_lo_n, al_hi_n)
        iCpC = ziv_add(iC, iCp)
        ibeta = ziv_add(
            ziv_sub((Q, Q), (qmul((4, 1), iC[0]), qmul((4, 1), iC[1]))),
            ziv_mul((qmul(Q2, ih[0]), qmul(Q2, ih[1])), iCpC),
        )
        iCF = ziv_add(iC, iF)
        if qlt(ibeta[1], iCF[0]):
            continue

        gm = qdiv(qadd(ig[0], ig[1]), Q2)
        dg = qdiv(qsub(ig[1], ig[0]), Q2)
        rm = qdiv(qadd(irho[0], irho[1]), Q2)
        dr = qdiv(qsub(irho[1], irho[0]), Q2)
        i_ph = (qmul(ih[0], c53), qmul(ih[1], c53))
        i_qh = (qadd(qmul(Q2, ih[0]), c33), qadd(qmul(Q2, ih[1]), c33))
        i_1pr = (qadd(Q1, irho[0]), qadd(Q1, irho[1]))
        i_kCp_m = ziv_sub(i_ph, (qmul(gm, i_qh[0]), qmul(gm, i_qh[1])))
        shift_m = qadd(qadd(qmul((4, 1), gm), qmul(Y_eff, qsub(g0, gm))), B0)
        m5p6g = qadd((-5, 1), qmul((6, 1), gm))
        i_rc = ziv_sub(
            ziv_mul(ih, ziv_add((m5p6g, m5p6g), i_kCp_m)),
            (shift_m, shift_m),
        )
        r_shift = qmul(C_xi, qsub(qadd(qmul(Q2, rm), Q1), Q))
        i_rlin = ziv_add(i_rc, (r_shift, r_shift))
        rl_abs = qmax(qmax(i_rlin[0], qneg(i_rlin[0])), qmax(i_rlin[1], qneg(i_rlin[1])))
        f_rho_hi = qadd(
            qadd(
                qsub(qmul(rm, i_rc[1]), qmul(C_xi, qmul(qadd(Q1, rm), qsub(Q, rm)))),
                qmul(dr, rl_abs),
            ),
            qmul(C_xi, qmul(dr, dr)),
        )
        M_gm = qsub(
            qadd(
                qadd(
                    qadd(
                        qsub(qsub(qmul(qsub(Q2, gm), Q), qmul(Y_eff, qsub(g0, gm))), B0),
                        f_rho_hi,
                    ),
                    ziv_mul(iCp, i_kCp_m)[1],
                ),
                qmul(qmul(Q2, qsub(Q1, gm)), iF[1]),
            ),
            qmul(gm, ial[0]),
        )
        i_Ag = ziv_add(
            ziv_sub(
                ziv_sub(ziv_sub((qneg(Q), qneg(Q)), ziv_mul(iCp, i_qh)), (qmul(Q2, iF[0]), qmul(Q2, iF[1]))),
                ial,
            ),
            ziv_add(
                ziv_mul(irho, ziv_sub(ziv_mul(ih, (qsub((6, 1), i_qh[1]), qsub((6, 1), i_qh[0]))), ((4, 1), (4, 1)))),
                (qmul(Y_eff, i_1pr[0]), qmul(Y_eff, i_1pr[1])),
            ),
        )
        ag_abs = qmax(qmax(i_Ag[0], qneg(i_Ag[0])), qmax(i_Ag[1], qneg(i_Ag[1])))
        g_err = qmul(dg, ag_abs)

        igmh = ziv_pos(ziv_sub(ig, ih))
        i_rem = ziv_pos(ziv_sub(irho, iCpC))
        i_h_del = ziv_add(ih, ziv_div(iCp, irho))
        s4_lo = qmul(qmul(Q2, i_rem[0]), qmul(igmh[0], i_h_del[0]))
        i_r2 = ziv_div(ziv_add(iCp, iF), ial)
        s2e_lo = qmul(qmul(Q2, iF[0]), qmax(Q0, qsub(Q1, i_r2[1])))
        i_FgCp = ziv_pos(ziv_sub(iF, ziv_mul(ig, iCp)))
        i_gFm = ziv_sub(ziv_div(ig, iF), ziv_div((Q1, Q1), ial))
        s2b_lo = qmul(qmul(Q2, i_FgCp[0]), qmax(Q0, qmul(qadd(iCp[0], iF[0]), i_gFm[0])))
        if qgt(ibeta[0], Q0) and qge(ibeta[0], iCF[0]):
            s1b_lo = qmul(qmax(Q0, qsub(ibeta[0], iCF[1])), qmax(Q0, qsub(qdiv(iCF[0], ibeta[1]), qsub(Q1, ig[0]))))
        else:
            s1b_lo = Q0

        M_hi = qsub(qsub(qsub(qsub(qadd(M_gm, g_err), s4_lo), s2e_lo), s2b_lo), s1b_lo)
        R_lo = qadd(qadd(B0, qmul(Y_eff, qsub(g0, ig[1]))), qmul(C_xi, qsub(Q, irho[1])))
        ok_b0 = qlt(M_hi, Q0)
        if ok_b0 and qlt(R_lo, Q0):
            opQ_Cxi = qmul(one_p_Q, C_xi)
            i_rc_Q = ziv_add(
                ziv_sub(
                    ziv_mul(ih, ziv_add((m5p6g, m5p6g), i_kCp_m)),
                    (qmul((4, 1), gm), qmul((4, 1), gm)),
                ),
                (opQ_Cxi, opQ_Cxi),
            )
            R_gm_Q = qadd(qadd(B0, qmul(Y_eff, qsub(g0, gm))), qmul(C_xi, Q))
            M_gm_Q = qsub(
                qadd(
                    qadd(
                        qadd(
                            qsub(qmul(qsub(Q2, gm), Q), qmul(one_p_Q, R_gm_Q)),
                            ziv_mul(irho, i_rc_Q)[1],
                        ),
                        ziv_mul(iCp, i_kCp_m)[1],
                    ),
                    qmul(qmul(Q2, qsub(Q1, gm)), iF[1]),
                ),
                qmul(gm, ial[0]),
            )
            opQ_Y = qmul(Y_eff, one_p_Q)
            i_Ag_Q = ziv_add(
                ziv_sub(
                    ziv_sub(ziv_sub((qneg(Q), qneg(Q)), ziv_mul(iCp, i_qh)), (qmul(Q2, iF[0]), qmul(Q2, iF[1]))),
                    ial,
                ),
                ziv_add(
                    ziv_mul(irho, ziv_sub(ziv_mul(ih, (qsub((6, 1), i_qh[1]), qsub((6, 1), i_qh[0]))), ((4, 1), (4, 1)))),
                    (opQ_Y, opQ_Y),
                ),
            )
            agq_abs = qmax(qmax(i_Ag_Q[0], qneg(i_Ag_Q[0])), qmax(i_Ag_Q[1], qneg(i_Ag_Q[1])))
            g_err_Q = qmul(dg, agq_abs)
            M_Q_hi = qsub(qsub(qsub(qsub(qadd(M_gm_Q, g_err_Q), s4_lo), s2e_lo), s2b_lo), s1b_lo)
            ok_b0 = qlt(M_Q_hi, Q0)
        if ok_b0:
            continue
        must(depth < 22, f"{tag}: B0 depth fail")
        widths = [
            qmul(qsub(ig[1], ig[0]), (6, 1)),
            qmul(qsub(iCp[1], iCp[0]), (3, 1)),
            qmul(qsub(iF[1], iF[0]), (4, 1)),
            qmul(qsub(ih[1], ih[0]), (6, 1)),
            qmul(qsub(irho[1], irho[0]), (4, 1)),
        ]
        kb = 0
        for idx_w in range(1, 5):
            if qgt(widths[idx_w], widths[kb]):
                kb = idx_w
        boxes = [ig, iCp, iF, ih, irho]
        lc, hc = boxes[kb]
        mc = qdiv(qadd(lc, hc), Q2)
        for sub_iv in ((lc, mc), (mc, hc)):
            nb = list(boxes)
            nb[kb] = sub_iv
            stack.append((nb[3], nb[0], nb[2], nb[1], nb[4], depth + 1))


_F1_MEMO_Z = {}


def local_F1_ub_z(q, d_min, xl, xr, tau, EB_min, PB1_min):
    c = qsub(Q1, q)
    d_lo_x = qadd(d_min, xl)
    d_hi_x = qadd(d_min, xr)
    ckey = (q, d_min)
    cached = _F1_MEMO_Z.get(ckey)
    if cached is None or qlt(cached[0], d_hi_x):
        d_cap = qmax(d_hi_x, qadd(d_min, (60, 100)))
        ell_max = Q1
        while True:
            mx = lj_z(q, 2, ell_max)
            for k in range(3, 16):
                v = lj_z(q, k, ell_max)
                if qgt(v, mx):
                    mx = v
            if qgt(mx, d_cap):
                break
            ell_max = qadd(ell_max, (1, 10))
        ells = [qmake(100 + 5 * k, 100) for k in range(18)]
        cur = (190, 100)
        while qle(cur, (250, 100)):
            ells.append(cur)
            cur = qadd(cur, (2, 100))
        cur = (260, 100)
        while qlt(cur, ell_max):
            ells.append(cur)
            cur = qadd(cur, (10, 100))
        ells.append(ell_max)
        rows = []
        for i in range(len(ells) - 1):
            ea, eb = ells[i], ells[i + 1]
            d_lo = d_lb_iv_z(q, ea, eb, d_min)
            c0_hi = None
            c1_hi = None
            qH_hi = None
            for k in range(2, 8):
                ca, cb = ck_z(q, k, ea), ck_z(q, k, eb)
                ha, hb = hk_z(q, k, ea), hk_z(q, k, eb)
                m0 = qmax(ca, cb)
                m1 = qmax(qadd(ca, ha), qadd(cb, hb))
                mq = qmax(qadd(qmul(q, ea), ha), qadd(qmul(q, eb), hb))
                c0_hi = m0 if c0_hi is None else qmin(c0_hi, m0)
                c1_hi = m1 if c1_hi is None else qmin(c1_hi, m1)
                qH_hi = mq if qH_hi is None else qmin(qH_hi, mq)
            rows.append((ea, eb, d_lo, c0_hi, c1_hi, qH_hi, qmul(q, eb), qdiv(q, ea)))
        cached = (d_cap, rows)
        _F1_MEMO_Z[ckey] = cached

    worst = Q0
    d_lo_t = qadd(d_lo_x, tau)
    must(qgt(d_lo_t, Q0), "Local F1: d+tau<=0")
    for ea, eb, d_lo, c0_hi, c1_hi, qH_hi, q_eb, qe_hi in cached[1]:
        if qgt(d_lo, d_hi_x):
            continue
        s0_hi = qmin(
            qmin(qsub(qsub(q_eb, EB_min), tau), qsub(qsub(qadd(d_hi_x, c0_hi), PB1_min), tau)),
            qmin(qsub(qadd(d_hi_x, c0_hi), tau), qsub(qadd(qmul(Q2, d_hi_x), c1_hi), tau)),
        )
        if qle(s0_hi, Q0):
            continue
        sq_hi = qmin(qsub(qsub(qsub(q_eb, c), tau), PB1_min), qsub(qsub(qadd(d_hi_x, qH_hi), c), tau))
        v12 = qdiv(qmul(c, s0_hi), qadd(s0_hi, d_lo_t))
        if qlt(sq_hi, Q0):
            v13 = qdiv(qmul(qe_hi, s0_hi), qsub(s0_hi, sq_hi))
        else:
            v13 = qadd(qe_hi, qdiv(qmul(qsub(c, qe_hi), sq_hi), qadd(sq_hi, d_lo_t)))
        val = qmin(v12, v13)
        if qgt(val, worst):
            worst = val
    return worst


def cert_local_seg_z(q, s3, M_glob, delta0, g0, B0, xl, xr, tau, E0, EB_min, PB1_min, tag):
    c = qsub(Q1, q)
    d_min = s3["d_min"]
    xmax_g = qsub(Q1, d_min)
    eps = qsub(M_glob, delta0)
    grid_rows = s3["grid_rows"]
    U0_4, U1_4, c0_4, G4 = s3["U0_4"], s3["U1_4"], s3["c0_4"], s3["G4"]
    half_U14 = qdiv(U1_4, Q2)
    cE4 = qadd(half_U14, Q1)
    dE4 = qsub(half_U14, G4)

    J_ub = local_F1_ub_z(q, d_min, xl, xr, tau, EB_min, PB1_min)
    hat_B = qadd(qadd(qadd(qmul(qsub(Q1, g0), tau), qmul(g0, qadd(Q2, delta0))), qsub(B0, Q1)), qadd(q, J_ub))
    room = qsub(delta0, hat_B)
    must(qgt(room, Q0), f"{tag}: room <= 0")

    def Aj_l(j):
        return qsub(qsub(qadd(U0_4, qmul(half_U14, qadd(qmul(xmax_g, (j + 1, 1)), eps))), qmul(d_min, (j - 1, 1))), tau)
    must(qle(qsub(Aj_l(9), qmul(cE4, xl)), Q0), f"{tag}: F9")
    must(qle(qsub(qadd(qmul((8, 1), xmax_g), eps), xl), s3["e_max_c4"]), f"{tag}: e8")
    must(qlt(qmul(half_U14, xmax_g), d_min), f"{tag}: Aj dec")
    must(qgt(qmul(dE4, xmax_g), Q0), f"{tag}: Dj inc")
    A4 = Aj_l(4)
    D4 = qsub(qadd(qsub(U0_4, c0_4), qmul(half_U14, qadd(qmul((5, 1), xmax_g), eps))), qmul(G4, qadd(qmul((4, 1), xmax_g), eps)))
    E3_max = qdiv(A4, cE4)
    must(qgt(qsub(D4, qmul(dE4, E3_max)), Q0), f"{tag}: D4_min")
    must(qle(Q0, E0) and qle(E0, E3_max), f"{tag}: E0")
    den_E0 = qsub(D4, qmul(dE4, E0))
    f4_0 = qdiv(qmul(q, qsub(A4, qmul(cE4, E0))), den_E0)
    num_sl = qsub(qmul(cE4, D4), qmul(dE4, A4))
    must(qgt(num_sl, Q0), f"{tag}: F4 conc")
    sl_4 = qdiv(qmul(q, num_sl), qmul(den_E0, den_E0))
    must(qgt(sl_4, (32, 100)), f"{tag}: sl_4")
    assert_quad_pos_R(
        qmul((32, 100), qsub(U1_4, G4)),
        qsub(qmul((32, 100), qsub(U0_4, c0_4)), qmul(q, U1_4)),
        qmul(q, qsub(qadd(qadd(qmul((3, 1), d_min), xl), tau), U0_4)),
        f"{tag}: Fi<=0.32ei",
    )

    x2e = qadd(qmul(Q2, xmax_g), eps)
    x3e = qadd(qmul((3, 1), xmax_g), eps)
    x4e = qadd(qmul((4, 1), xmax_g), eps)
    y_max = qmax(Q0, qsub(x2e, xl))
    z_max = qmax(Q0, qsub(x3e, xl))
    R2_lo = qadd(qadd(d_min, xl), tau)

    def l_U(ev):
        u, _ = grid_fetch_z(grid_rows, ev)
        return u if u is not None else qadd(U0_4, qmul(U1_4, ev))

    def l_C(ev):
        _, cv = grid_fetch_z(grid_rows, ev)
        return cv if cv is not None else qadd(c0_4, qmul(G4, ev))

    stack = [(Q0, y_max, Q0, z_max, 0)]
    vis = 0
    while stack:
        vis += 1
        must(vis <= 8000, f"{tag}: box cap")
        yl, yr, zl, zr, depth = stack.pop()
        if qgt(qadd(qadd(xl, yl), zl), x3e):
            continue
        U2 = qmin(l_U(yr), qadd(l_U(zr), qsub(zr, yl)))
        C2 = l_C(yr)
        if qle(U2, R2_lo):
            f2_ub = Q0
        elif qgt(R2_lo, C2):
            f2_ub = qdiv(qmul(q, qsub(U2, R2_lo)), qsub(U2, C2))
        else:
            f2_ub = qadd(q, qdiv(qmul(c, qsub(C2, R2_lo)), qadd(qadd(d_min, yl), C2)))
        e4_ub = qmax(Q0, qsub(x4e, qadd(qadd(xl, yl), zl)))
        U3 = qmin(l_U(zr), qadd(l_U(e4_ub), qsub(e4_ub, zl)))
        C3 = l_C(zr)
        R3_lo = qadd(qadd(qadd(qmul(Q2, d_min), xl), yl), tau)
        if qle(U3, R3_lo):
            f3_ub = Q0
        elif qgt(R3_lo, C3):
            f3_ub = qdiv(qmul(q, qsub(U3, R3_lo)), qsub(U3, C3))
        else:
            f3_ub = qadd(q, qdiv(qmul(c, qsub(C3, R3_lo)), qadd(qadd(d_min, zl), C3)))
        f4_ub = qmax(Q0, qadd(f4_0, qmul(sl_4, qsub(E0, qadd(qadd(xl, yl), zl)))))
        if qlt(qadd(qadd(f2_ub, f3_ub), f4_ub), room):
            continue
        must(depth < 14, f"{tag}: depth fail")
        if qge(qsub(yr, yl), qsub(zr, zl)):
            ym = qdiv(qadd(yl, yr), Q2)
            stack.append((yl, ym, zl, zr, depth + 1))
            stack.append((ym, yr, zl, zr, depth + 1))
        else:
            zm = qdiv(qadd(zl, zr), Q2)
            stack.append((yl, yr, zl, zm, depth + 1))
            stack.append((yl, yr, zm, zr, depth + 1))


def chk_sec61_z(q, s3, s4g, s61):
    c = qsub(Q1, q)
    Q = qdiv(q, c)
    L0 = qsub(Q1, qmul(Q2, Q))
    d_min = s3["d_min"]
    M_glob = s4g["M_global"]
    xmax_g = qsub(Q1, d_min)

    al_lo = s61["al_lo"]
    b_lo3 = qsub(qsub(Q1, al_lo), Q)
    c2_3 = qadd(Q1, qmul(Q2, qsub(Q1, al_lo)))
    c3_3 = qsub(Q1, qmul(Q2, al_lo))
    must(qgt(qmul((1, 4), qsub(c2_3, (1, 2))), Q), "T2 S3 beta")
    a1_3 = qadd(c2_3, qmul(Q2, c3_3))
    a2_3 = qadd((4, 1), qmul(Q2, c3_3))
    must(qgt(qadd(qsub(a1_3, qmul(Q2, qmul(a2_3, (1, 4)))), (6, 16)), Q0), "T2 S3 deriv")
    must(qgt(qadd(qsub(qmul(a1_3, b_lo3), qmul(a2_3, qpow(b_lo3, 2))), qmul(Q2, qpow(b_lo3, 3))), Q), "T2 S3 cub")

    al_hi = s61["al_hi"]
    must(qgt(qmul(al_hi, qsub(qsub(Q2, Q), al_hi)), Q), "T2 S4")

    b_lo = qsub(qsub(Q1, Q), al_hi)
    must(qgt(b_lo, (179, 1000)), "T2 S5 b_lo")
    must(qgt(qmul((262, 1000), qsub(qsub((3, 1), qmul(Q2, al_hi)), qmul(Q2, (262, 1000)))), Q), "T2 S5 beta")
    rho_lo5 = qsub(qsub(Q1, al_hi), (262, 1000))
    must(qlt(qdiv(qsub(Q, b_lo), qmul(Q2, rho_lo5)), (366, 1000)), "T2 S5 h")
    c_j3 = qadd(Q1, al_lo)
    c_r3 = qadd(Q2, qmul((3, 1), al_lo))
    must(qgt(qsub(qadd(c_j3, qmul(c_r3, qsub(Q1, al_hi))), qmul(Q2, qmul(c_r3, (262, 1000)))), Q0), "T2 S5 deriv")
    must(qgt(qmul(b_lo, qadd(c_j3, qmul(c_r3, qsub(qsub(Q1, al_hi), b_lo)))), Q), "T2 S5 j3k4")

    h_min8_lb = s61["h_min8_lb"]
    d_lo8_lb = s61["d_lo8_lb"]
    must(qgt(qdiv(L0, qsub(Q1, Q)), h_min8_lb), "T2 S8 h_min8")
    must(qgt(qsub(qsub(Q2, h_min8_lb), qdiv(qsub(Q, b_lo), qmul(qmul(Q2, Q), h_min8_lb))), d_lo8_lb), "T2 S8 d_lo8")

    h_cut = s61["h_lo"]
    rho_10 = qmul(qsub(Q1, Q), qsub(Q1, h_cut))
    C_10 = qmul(h_cut, Q)
    LmC_10 = qsub(L0, C_10)
    u_10 = qdiv(qmul(qsub(Q1, h_cut), LmC_10), C_10)
    def G6_z(x):
        s = Q0
        omx = qsub(Q1, x)
        for i in range(6):
            s = qadd(s, qmul((6 - i, 1), qpow(omx, i)))
        return s
    def G5_z(x):
        s = Q0
        omx = qsub(Q1, x)
        for i in range(5):
            s = qadd(s, qmul((5 - i, 1), qpow(omx, i)))
        return s
    Gu10 = G6_z(u_10)
    G5u10 = G5_z(u_10)
    m10 = (95, 1000)
    al10 = qsub(Q, m10)
    F10a = qsub(m10, qmul(d_lo8_lb, LmC_10))
    V0a = G5_z(qdiv(qmul(d_lo8_lb, LmC_10), F10a))
    br10a = qadd(
        qsub(qadd(qmul(qmul(Q2, rho_10), qsub((7, 1), qmul(h_cut, Gu10))), qmul((7, 1), al10)), qmul(qadd((6, 1), V0a), F10a)),
        qmul(d_lo8_lb, qsub(qmul(L0, V0a), qmul(C_10, G5u10))),
    )
    must(qgt(qmul(c, br10a), qadd(Q2, M_glob)), "T2 S10a")
    a10b = qsub(qsub(Q2, h_min8_lb), qdiv(qsub(qsub(qmul((3, 1), Q), Q1), m10), qmul(qmul(Q2, Q), h_min8_lb)))
    must(qgt(qdiv(Q1, qmul(qmul(Q2, Q), h_cut)), (5, 1)), "T2 S10b sl")
    m_max10 = qsub(Q, al_lo)
    must(qlt(qmul((5, 1), LmC_10), Q1), "T2 S10b mono")
    F10b = qsub(m_max10, qmul(LmC_10, qadd(a10b, qmul((5, 1), qsub(m_max10, m10)))))
    V0b = G5_z(qdiv(qmul(a10b, LmC_10), F10b))
    br10b = qadd(
        qsub(qadd(qmul(qmul(Q2, rho_10), qsub((7, 1), qmul(h_cut, Gu10))), qmul((7, 1), al_lo)), qmul(qadd((6, 1), V0b), F10b)),
        qmul(a10b, qsub(qmul(L0, V0b), qmul(C_10, G5u10))),
    )
    must(qgt(qmul(c, br10b), qadd(Q2, M_glob)), "T2 S10b")

    h_hi = s61["h_hi"]
    for ep in (h_hi, (366, 1000)):
        C0 = qmul(Q, ep)
        Z = qsub(qmul(qmul(Q2, C0), qsub(Q2, ep)), qsub(Q, L0))
        must(qgt(qmul(qsub(qadd(Q, qmul((3, 1), L0)), C0), Z), qmul(Q, qsub(qmul((3, 1), C0), qmul(Q2, L0)))), "T2 S11 h_hi")
    must(qgt(L0, qmul(qmul((84, 100), Q), h_hi)), "T2 S11 L0>0.84C")
    CpU = qdiv(b_lo, qmul(Q2, Q))
    must(qgt(CpU, s61["CpU_lb"]), "T2 S11 CpU")

    p_C = [Q0, Q]
    p_Z = [qsub(L0, Q), qmul((4, 1), Q), qmul((-2, 1), Q)]
    p_An = poly_diff([Q0, qmul(Q2, Q)], p_Z)
    p_D0 = [Q1, Q2]
    p_2LmC = [qmul(Q2, L0), qneg(Q)]
    p_Ad = poly_sum(poly_prod(p_D0, p_2LmC), [Q0, qmul(Q2, L0)])
    p_Sn = poly_sum([Q], poly_smul(p_Z, Q2))
    p_Sd = [qsub(Q, L0), qmul((5, 1), Q)]
    p_B0 = poly_sum(poly_smul(p_Ad, Q2), p_An)
    p_T0 = poly_sum([Q0, Q0, qmul(Q2, Q)], p_Z)
    p_k0 = [qmul((3, 1), L0), qmul((-4, 1), Q)]
    p_T0m2k0 = poly_diff(p_T0, poly_smul(p_k0, Q2))

    h_subs = s61["h_subintervals"]
    must(qeq(h_subs[0]["hl"], h_cut) and qeq(h_subs[-1]["hr"], h_hi), "T2 h_subs ends")
    for idx in range(len(h_subs) - 1):
        must(qeq(h_subs[idx]["hr"], h_subs[idx + 1]["hl"]), "T2 h_subs contig")

    for sub in h_subs:
        hl, hr, rho_min = sub["hl"], sub["hr"], sub["rho_min"]
        tL = qsub(qsub(Q1, Q), rho_min)
        for ep in (hl, hr):
            tC = qmul(rho_min, ep)
            tZ = qsub(qmul(qmul(Q2, tC), qsub(Q2, ep)), qsub(Q, tL))
            must(qgt(qsub(qmul((3, 1), tC), qmul(Q2, tL)), Q0), "T2 rho 3tC-2tL")
            must(qgt(qmul(qsub(qadd(qsub(Q1, Q), qmul(Q2, tL)), tC), tZ), qmul(Q, qsub(qmul((3, 1), tC), qmul(Q2, tL)))), "T2 rho_min")

        branches = sub["branches"]
        must(branches[0]["a_lo"] == "a0" and branches[-1]["a_hi"] == "A", "T2 br ends")
        for bi in range(len(branches) - 1):
            a_r = branches[bi]["a_hi"]
            a_l = branches[bi + 1]["a_lo"]
            if isinstance(a_r, tuple) and isinstance(a_l, tuple):
                must(qeq(a_r, a_l), "T2 br contig")
            else:
                must(a_r == a_l, "T2 br contig str")

        for br in branches:
            b_tag = f"h[{qstr(hl)},{qstr(hr)}]:{br['tag']}"
            K3 = br["K3"]
            delta0 = br["delta0"]
            g0 = br["g0"]
            g_min = br["g_min"]
            al_hi_b = br["al_hi_b"]
            use_P2 = br["use_P2"]
            ks = br["ks"]
            must(qge(ks, Q0) and qle(ks, (15, 1)), f"{b_tag}: ks range")
            x0_tan = br["x0_tan"]
            f0, f1 = br["f_line"]
            extra_f = br["extra_f"]
            x_min = br["x_min"]
            C_xi = br["C_xi"]

            if K3 == 4:
                must(isinstance(br["a_lo"], tuple), f"{b_tag}: K3=4 a_lo")
                must(qgt(L0, qmul(Q, hr)), f"{b_tag}: K3=4 L0>Q*hr")

            (k0_t, k1_t), (m0_t, m1_t) = cert_tangents_z(x0_tan, K3, b_tag)
            prd_lo = qsub(qdiv(Q1, qmul(Q2, hr)), qsub(Q2, hr))
            a_lo_sub = qsub(qsub(Q2, hl), qdiv(qsub(Q, b_lo), qmul(qmul(Q2, Q), hl)))
            if isinstance(br["a_lo"], tuple):
                a_lo_sub = qmax(a_lo_sub, br["a_lo"])
            must(qgt(qadd(prd_lo, a_lo_sub), Q0), f"{b_tag}: prd_lo+a_lo_sub")
            dW_lo = qmin(prd_lo, qmul(a_lo_sub, qadd(Q1, hl)))
            neg_Gp = Q0
            omhr = qsub(Q1, hr)
            for i in range(1, 6):
                neg_Gp = qadd(neg_Gp, qmul((i * (6 - i), 1), qpow(omhr, i - 1)))
            R_hl = Q0
            omhl = qsub(Q1, hl)
            for i in range(7):
                R_hl = qadd(R_hl, qpow(omhl, i))
            if K3 == 5:
                K1_lo = qsub(m0_t, qmul(m1_t, (16, 100)))
                deriv_11 = qadd(
                    qadd(
                        qadd(qmul((-2, 1), R_hl), qmul(qsub(qmul(Q2, neg_Gp), m1_t), CpU)),
                        qadd(qmul((18, 1), dW_lo), qmul((15, 1), a_lo_sub)),
                    ),
                    qmul(hr, qmin(Q0, K1_lo)),
                )
            else:
                deriv_11 = qadd(
                    qadd(
                        qadd(qmul((-2, 1), R_hl), qmul(qsub(qmul(Q2, neg_Gp), m1_t), CpU)),
                        qadd(qmul((15, 1), dW_lo), qmul((15, 1), a_lo_sub)),
                    ),
                    qmul(hr, (-12, 1)),
                )
            K_xi = qmul(deriv_11, c)
            must(qge(K_xi, (3, 1)), f"{b_tag}: K_xi < 3")
            must(qgt(qmul(qsub(Q1, g0), K_xi), C_xi), f"{b_tag}: (1-g0)K_xi")

            def ep_polys_z(ep):
                if ep == "a0":
                    return p_Sn, p_Sd, poly_diff(poly_prod([qneg(L0), qmul((3, 1), Q)], p_Sn), poly_prod(p_Z, p_Sd))
                if ep == "A":
                    return p_An, p_Ad, poly_smul(p_An, L0)
                p_4 = [Q, qmul((4, 1), Q)]
                p_2 = [Q, qmul(Q2, Q)]
                en, ed = (ep[0], 1), (ep[1], 1)
                p_w = poly_smul(p_4, ed)
                p_p = poly_smul(p_4, en)
                assert_poly_pos_bern(poly_diff(poly_smul(p_Sd, en), poly_smul(p_Sn, ed)), hl, hr, f"{b_tag} ac>a0")
                assert_poly_pos_bern(poly_diff(poly_smul(p_An, ed), poly_smul(p_Ad, en)), hl, hr, f"{b_tag} ac<A")
                p_QpZ = poly_sum([Q], p_Z)
                p_Qp2Z = poly_sum([Q], poly_smul(p_Z, Q2))
                p_LmC = [L0, qneg(Q)]
                fn1 = poly_smul(poly_diff(poly_prod(p_QpZ, p_4), poly_prod(p_2, p_Qp2Z)), ed)
                fn2 = poly_smul(poly_prod(p_2, p_LmC), en)
                return p_p, p_w, poly_diff(fn1, fn2)

            a_hi_ub = qsub(Q1, extra_f)
            if use_P2:
                must(qgt(poly_at(p_T0m2k0, hl), (90, 1000)), f"{b_tag}: P2 T0-2k0")
                assert_poly_pos_bern(poly_diff(poly_smul(p_Ad, (85, 100)), p_An), hl, hr, f"{b_tag} A<0.85")
                nu_lo = qdiv(poly_at(p_T0m2k0, hl), qmul(qmul(Q, hr), qpow((285, 100), 2)))
            else:
                nu_lo = qsub((3, 2), qdiv(L0, qmul(Q, hl)))
            if qgt(qmul((70, 1), nu_lo), m1_t):
                quad_pen = Q0
            else:
                must(isinstance(br["a_lo"], tuple) and qge(a_hi_ub, br["a_lo"]), f"{b_tag}: quad_pen")
                w_a = qsub(a_hi_ub, br["a_lo"])
                quad_pen = qdiv(qmul(qmul(qmul(Q, hr), qmul(m1_t, m1_t)), qmul(w_a, w_a)), (1120, 1))
            must(qgt(qsub(qsub(qmul(Q2, neg_Gp), m1_t), qmul(Q2, ks)), Q0), f"{b_tag}: U-mono")

            target_J = qadd(qmul(qadd(Q2, delta0), qadd(Q1, Q)), quad_pen)
            c_Q_J = qmul((18, 1), Q) if K3 == 5 else qmul((15, 1), Q)
            c_M_J = (-4, 1) if K3 == 5 else (-1, 1)
            c_F_J = (-18, 1) if K3 == 5 else (-15, 1)
            for end_spec in (br["a_lo"], br["a_hi"]):
                p_p, p_w, p_Fn = ep_polys_z(end_spec)
                p_Mn = poly_diff(poly_prod(p_An, p_w), poly_prod([Q0, qmul(Q2, L0)], p_p))
                if use_P2:
                    t1 = poly_prod(poly_sum(poly_prod(p_T0, p_Ad), poly_prod(p_k0, p_An)), poly_prod(p_B0, p_w))
                    t2 = poly_prod(p_T0m2k0, poly_prod(poly_diff(poly_prod(p_An, p_w), poly_prod(p_Ad, p_p)), p_Ad))
                    p_X = poly_sum(t1, t2)
                    p_Y = poly_prod(p_C, poly_prod(poly_prod(p_B0, p_B0), p_w))
                else:
                    p_X = poly_sum(poly_prod(p_T0, p_w), poly_prod([qmul(Q2, L0), qmul((-3, 1), Q)], p_p))
                    p_Y = poly_smul(poly_prod(p_C, p_w), Q2)
                assert_poly_pos_bern(p_X, hl, hr, f"{b_tag} X>0")
                assert_poly_pos_bern(poly_diff(p_Y, p_X), hl, hr, f"{b_tag} X<Y")
                p_D1 = poly_sum(
                    poly_diff(p_Fn, poly_smul(p_p, L0)),
                    poly_sum(poly_prod(p_T0, p_w), poly_prod([qmul(Q2, L0), qmul((-3, 1), Q)], p_p)),
                )
                p_Y2 = poly_prod(p_Y, p_Y)
                p_XY = poly_prod(p_X, p_Y)
                p_X2 = poly_prod(p_X, p_X)
                p_KXY = poly_sum(poly_smul(p_Y2, k0_t), poly_sum(poly_smul(p_XY, k1_t), poly_smul(p_X2, (35, 1))))
                part1 = poly_sum(
                    poly_smul(poly_prod(p_D0, p_w), qsub(c_Q_J, target_J)),
                    poly_sum(
                        poly_smul(p_Mn, c_M_J),
                        poly_prod(
                            poly_sum(poly_smul(p_Fn, c_F_J), poly_sum(poly_smul(p_p, qmul((15, 1), L0)), poly_smul(p_D1, ks))),
                            p_D0,
                        ),
                    ),
                )
                part2 = poly_sum(
                    poly_smul(poly_prod(p_w, p_KXY), Q2),
                    poly_sum(
                        poly_prod(p_p, poly_prod(poly_sum(poly_smul(p_Y, m0_t), poly_smul(p_X, m1_t)), p_Y)),
                        poly_smul(poly_prod(p_w, p_XY), qmul(Q2, ks)),
                    ),
                )
                p_Pstar = poly_diff(poly_prod(part1, p_Y2), poly_prod(poly_prod(p_C, p_D0), part2))
                assert_poly_pos_bern(p_Pstar, hl, hr, f"{b_tag} P*>0")

            p_p_hi, p_w_hi, _ = ep_polys_z(br["a_hi"])
            p_gd = poly_diff(poly_smul(poly_sum(poly_prod(p_Z, p_w_hi), poly_prod(p_2LmC, p_p_hi)), g0), poly_prod([Q0, Q0, qmul(Q2, Q)], p_p_hi))
            assert_poly_pos_bern(p_gd, hl, hr, f"{b_tag} g<g0")

            p_fh = [f0, qneg(f1)]
            p_p_lo, p_w_lo, p_Fn_lo = ep_polys_z(br["a_lo"])
            assert_poly_pos_bern(poly_diff(poly_prod(p_fh, p_w_lo), p_Fn_lo), hl, hr, f"{b_tag} Fe_lo")
            if qge(qmul(Q, hr), L0):
                _, p_w_hi2, p_Fn_hi2 = ep_polys_z(br["a_hi"])
                assert_poly_pos_bern(poly_diff(poly_prod(p_fh, p_w_hi2), p_Fn_hi2), hl, hr, f"{b_tag} Fe_hi")

            assert_poly_pos_bern(poly_diff(poly_smul(p_w_hi, qsub(Q1, extra_f)), p_p_hi), hl, hr, f"{b_tag} extra_f")
            a_hi_ub = qsub(Q1, extra_f)

            must(qgt(qsub(Q, b_lo), qmul(qmul(Q2, Q), qmul(hr, hr))), f"{b_tag}: d0 mono")
            must(qgt(qsub(qmul(Q2, L0), qmul(Q, hr)), Q0), f"{b_tag}: 2L0-Qhr")
            a_lo_eff = br["a_lo"] if isinstance(br["a_lo"], tuple) else a_lo_sub
            must(qgt(a_lo_eff, Q0), f"{b_tag}: a_lo_eff")
            al_cap = qmin(al_hi, qsub(Q, qmul(a_lo_eff, qsub(qmul(Q2, L0), qmul(Q, hr)))))
            must(qge(al_hi_b, al_cap), f"{b_tag}: al_hi_b")
            den_gm = qsub(al_hi_b, qmul(a_lo_eff, L0))
            must(qgt(den_gm, Q0), f"{b_tag}: den_gm")
            g_min_c = qmax(hl, qdiv(qmul(qmul(rho_min, hl), a_lo_eff), den_gm))
            must(qle(g_min, g_min_c), f"{b_tag}: g_min")
            must(qle(g_min, g0), f"{b_tag}: g_min>g0")

            w4_lo = qsub(qadd((3, 1), delta0), q)
            cert_w_ub_at_d_z(q, d_min, qadd(d_min, x_min), qsub(w4_lo, (1, 100000)), f"{b_tag} xmin")
            must(qgt(x_min, Q0), f"{b_tag}: xmin<=0")

            C_hi = qmul(Q, hr)
            C_lo = qmul(rho_min, hl)
            F_hi_br = qsub(f0, qmul(f1, hl))
            beta_lo_b = qmax(b_lo, qadd(L0, qmul(a_lo_eff, qsub(qmul(Q2, L0), C_hi))))
            F_lo_b = qmax(qmul(al_lo, beta_lo_b), qmul(a_lo_eff, L0))
            ex_f = qmax(Q0, qsub(F_lo_b, qmul(C_hi, a_hi_ub)))
            PB1_2 = qmul(c, qadd(qsub(beta_lo_b, C_hi), ex_f))
            PB1_3 = qmul(c, qmax(C_lo, qadd(qsub(beta_lo_b, F_hi_br), qmul(qmul(Q2, C_lo), qsub(Q1, a_hi_ub)))))
            PB1_min = qmin(PB1_2, PB1_3)
            EB_2 = qmul(c, qadd(qadd(qsub(qmul(Q2, beta_lo_b), C_hi), F_lo_b), qmul(Q2, ex_f)))
            EB_3 = qmul(
                c,
                qmax(
                    qadd(beta_lo_b, qmul((3, 1), C_lo)),
                    qadd(qsub(qmul(Q2, beta_lo_b), F_hi_br), qmul(C_lo, qsub((5, 1), qmul((3, 1), a_hi_ub)))),
                ),
            )
            EB_min = qmin(EB_2, EB_3)
            must(qgt(PB1_min, Q0) and qgt(EB_min, Q0), f"{b_tag}: PB1/EB")

            xmax_l = qadd(xmax_g, qsub(M_glob, delta0))
            segs = br["x_segments"]
            must(len(segs) >= 1 and qle(segs[0][0], x_min) and qge(segs[-1][1], xmax_l), f"{b_tag}: x_segs ends")
            for si in range(len(segs) - 1):
                must(qeq(segs[si][1], segs[si + 1][0]), f"{b_tag}: x_segs contig")

            done_b0 = {}
            for s_idx, (xl_s, xr_s, tau_s, B0_s, E0_s) in enumerate(segs):
                must(qle(tau_s, Q0) and qlt(xl_s, xr_s), f"{b_tag} s{s_idx}: bad seg")
                kt = (tau_s, B0_s)
                if kt not in done_b0:
                    cert_B0_box_z(
                        Q, hl, hr, g_min, g0, al_lo, al_hi_b, F_lo_b, f0, f1,
                        a_hi_ub, extra_f, rho_min, delta0, tau_s, B0_s, C_xi,
                        f"{b_tag} B0",
                    )
                    done_b0[kt] = True
                cert_local_seg_z(
                    q, s3, M_glob, delta0, g0, B0_s, qmax(xl_s, x_min), qmin(xr_s, xmax_l),
                    tau_s, E0_s, EB_min, PB1_min, f"{b_tag} s{s_idx}",
                )


def load_cert_z(path):
    with open(path, "r", encoding="utf-8") as fh:
        raw = json.load(fh)
    must(isinstance(raw, dict) and raw.get("schema") == "c104a-poset-balance-v1", "bad schema")
    q = read_qpair(raw["q"], "q")
    must(qgt(q, (3, 10)) and qlt(q, (1, 3)), "q range")

    rs3 = raw["sec3"]
    s3 = {k: read_qpair(rs3[k], f"s3.{k}") for k in [
        "d_min", "eta", "a_w", "a_ell", "b_ell", "vartheta", "mu_slope",
        "U0_g", "U1_g", "c0_g", "G2_g", "e_max_g",
        "U0_4", "U1_4", "c0_4", "G4", "e_max_w4", "e_max_c4",
    ]}
    s3["grid_rows"] = [(read_qpair(r[0], "ge"), read_qpair(r[1], "gu"), read_qpair(r[2], "gc")) for r in rs3["grid_rows"]]

    rs4g = raw["sec4_global"]
    s4g = {k: read_qpair(rs4g[k], f"s4g.{k}") for k in ["tau_global", "M_global", "C_le21", "C100_230", "E0_g"]}
    s4g["B_pieces"] = [(read_qpair(p[0], "b0"), read_qpair(p[1], "b1"), read_qpair(p[2], "b2"), read_qpair(p[3], "b3")) for p in rs4g["B_pieces"]]

    rs5 = raw["sec5"]
    s5 = {"c_H": read_qpair(rs5["c_H"], "cH"), "r_n2": read_qpair(rs5["r_n2"], "rn2")}

    rs62 = raw["sec6_l5"]
    s62 = {k: read_qpair(rs62[k], k) for k in ["b_cut", "u_max", "r_s"]}

    rs7 = raw["sec7"]
    s7 = {"C0_lat": read_qpair(rs7["C0_lat"], "C0"), "C1_lat": read_qpair(rs7["C1_lat"], "C1")}

    rs61 = raw["sec6_T2"]
    s61 = {k: read_qpair(rs61[k], k) for k in ["al_lo", "al_hi", "h_lo", "h_hi", "h_min8_lb", "d_lo8_lb", "CpU_lb"]}
    h_subs = []
    for sub in rs61["h_subintervals"]:
        brs = []
        for br in sub["branches"]:
            a_lo = br["a_lo"] if br["a_lo"] == "a0" else read_qpair(br["a_lo"], "a_lo")
            a_hi = br["a_hi"] if br["a_hi"] == "A" else read_qpair(br["a_hi"], "a_hi")
            must(isinstance(br["use_P2"], bool), "use_P2 bool")
            brs.append({
                "tag": str(br["tag"]),
                "a_lo": a_lo,
                "a_hi": a_hi,
                "K3": read_strict_int(br["K3"], "K3"),
                "use_P2": br["use_P2"],
                "ks": read_qpair(br["ks"], "ks"),
                "x0_tan": read_qpair(br["x0_tan"], "x0_tan"),
                "delta0": read_qpair(br["delta0"], "delta0"),
                "g0": read_qpair(br["g0"], "g0"),
                "g_min": read_qpair(br["g_min"], "g_min"),
                "al_hi_b": read_qpair(br["al_hi_b"], "al_hi_b"),
                "f_line": (read_qpair(br["f_line"][0], "f0"), read_qpair(br["f_line"][1], "f1")),
                "extra_f": read_qpair(br["extra_f"], "extra_f"),
                "x_min": read_qpair(br["x_min"], "x_min"),
                "C_xi": read_qpair(br["C_xi"], "C_xi"),
                "x_segments": [
                    (read_qpair(sg[0], "xl"), read_qpair(sg[1], "xr"), read_qpair(sg[2], "tau"), read_qpair(sg[3], "B0"), read_qpair(sg[4], "E0"))
                    for sg in br["x_segments"]
                ],
            })
        h_subs.append({
            "hl": read_qpair(sub["hl"], "hl"),
            "hr": read_qpair(sub["hr"], "hr"),
            "rho_min": read_qpair(sub["rho_min"], "rho_min"),
            "branches": brs,
        })
    s61["h_subintervals"] = h_subs
    return raw.get("label", "unknown"), q, s3, s4g, s5, s62, s7, s61


def main():
    t0 = time.monotonic()
    cert_path = sys.argv[1] if len(sys.argv) > 1 else "c104a_certificate.json"
    label, q, s3, s4g, s5, s62, s7, s61 = load_cert_z(cert_path)
    chk_sec3_z(q, s3)
    chk_sec4g_z(q, s3, s4g)
    chk_sec5_z(q, s3, s4g, s5)
    chk_sec62_z(q, s3, s4g, s62)
    chk_sec7_z(q, s3, s4g, s5, s7)
    chk_sec61_z(q, s3, s4g, s61)
    elapsed = time.monotonic() - t0
    print(f"V2_PASS | label={label} | q={qstr(q)} | M_global<{qstr(s4g['M_global'])} | h_subs={len(s61['h_subintervals'])} | branches={sum(len(s['branches']) for s in s61['h_subintervals'])} | time={elapsed:.2f}s")


if __name__ == "__main__":
    main()
