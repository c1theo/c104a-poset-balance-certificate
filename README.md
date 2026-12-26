# Exact-Rational Certificate for $C_{104} > 1921/6250 = 0.30736$ (Balance Constant of Finite Posets / 1/3-2/3 Conjecture)

Standalone, zero-float, zero-`ast.Div`, zero-`assert`, dual-verified exact-rational proof certificate establishing

$$C_{104} = \inf_{P} \delta(P) > \frac{1921}{6250} = 0.30736$$

for every finite poset $P$ that is not a chain, strictly improving the live record $30729/100000 = 0.30729$ ([Tir2026-104a-v3]) by $+7/100000 = +0.00007$ (7x larger than v3's $+1/100000$ advance over v2) and improving [Gu2026]'s $6141/20000 = 0.30705$ by $+31/100000 = +0.00031$.

Built strictly on the exact same seven literature axioms (`OneThird.Inputs` from [KS84] and [BC26]) as [Gu2026] and [Tir2026-104a-v1/v2/v3], with zero new unproved assumptions.

## Summary of Six Structural Tightenings

1. **Exact convex-$G(\ell)$ monotone step envelopes for $w(e)$ and $C(e)$ (Section 3 & Lemma 4.4):** 166-row exact monotone rational table on $e \in (0, 0.72]$ directly from [Gu2026, eq. (3.5) & Lemma 4.3] using exact endpoint convexity of $G_{j,v}(\ell)$ for $v \le 1/2$, plus bounded-$e$ linear envelopes up to $e = 1.68$ covering all $4 \le j \le 8$ uniformly.
2. **Concave $F_4$ tangent, exact $U_j$ difference bound & unified adaptive box prover (Global Prop. 4.1 & Local Prop. 4.2):** Tightens global displacement to $M < 89/125 = 0.712$ (vs $0.718$ in v3 and $0.782$ in [Gu2026]) using an 8-piece kink-free $B_*(x)$ envelope, applies all four $\mathbb{E}[B]$ and both $\Pr[B > 1]$ bounds across all $\ell \ge 1$, and certifies $(F_2)_+ + (F_3)_+ + \sum_{i \ge 4}(F_i)_+$ simultaneously via exact rational box subdivision.
3. **Split $K_3 = 4$ truncation & exact quadratic convexity deficit (Section 6.1, Steps 8-13):** Shifts `123`, `213`, `132` one step further from truncation 6 to truncation 5, replacing $4\alpha - 18F - Ca(G_5 - 3S_5)$ with $\alpha - 15F - Ca K_{1,4}(U)$ where $K_{1,4}(x) = -12 + 28x - 27x^2 + 12x^3 - 2x^4$ is globally concave ($K_{1,4}''(x) = -6(3 - 2x)^2 \le 0$), paired with an exact quadratic convexity deficit $Q h_r m_1^2 w^2 / 1120$ on narrow high-$a$ branches and uniform $a \ge a_{\mathrm{lo,sub}}$ bounds on $a_0$ branches across 16 $h$-subintervals (67 branches) on $[0.209, 0.295]$.
4. **Four new pairwise-disjoint prefix families in dual slack $S$ & 5D $\alpha$-eliminated $(g, \rho)$-centered box prover (Step 14):** Adds exact `BC152` slack from `12w4`/`21w4` ($w \notin \{3,4\}$), `134`/`143` via $B_{13}$, `134w`/`143w` ($w \neq 2$), and `14w` ($w \notin \{2,3\}$), eliminates $\alpha$ analytically ($\alpha_{\mathrm{eff}} = \max(\alpha_{\mathrm{lo}}, C' + F)$), centers $(g, \rho)$ at box midpoints after multiplying by $(1 + \rho)$, and sharpens $g \ge \rho_{\min} h_l a_{\mathrm{lo}} / (\alpha_{\mathrm{hi},b} - a_{\mathrm{lo}} L_0)$.
5. **Exact coupled-$\xi$ cancellation & contrapositive $x_{\min}$ (Step 14e):** Combines $h_1 \le 1 + q + \xi$ with $h_4 > 4 + \delta_0 + K_\xi \xi$ ($K_\xi \ge 3$) to prove $w_4 = h_4 - h_1 > 3 + \delta_0 - q$, then certifies $x > x_{\min}$ by exact contrapositive directly from eq. (3.5).
6. **Sharpened length-4 bounds for $\Pr[B > 1]$ and $\mathbb{E}[B]$ (Step 14):** Incorporates `134w`/`143w` ($w \neq 2$) when $2 \in D_5$ and `14w`/`142w`/`124w`/`214w` when $3 \in D_5$.

See [`PROOF.md`](PROOF.md) for the complete mathematical derivation.

## Files

- `c104a_certificate.json`: Exact integer-pair `[num, den]` certificate for $C_{104} > 1921/6250 = 0.30736$ ($M < 89/125 = 0.712$, 16 $h$-subintervals, 67 branches).
- `tir2026_v3_control.json`: Positive-control certificate for the prior record $30729/100000 = 0.30729$ ([Tir2026-104a-v3], $M < 359/500 = 0.718$, 10 $h$-subintervals, 17 branches).
- `verify_c104a_v1.py`: Independent Verifier V1 (`fractions.Fraction`, Mobius positivity, 15-term $e$, 13-term $\ln$, zero float, zero `ast.Div`, zero `assert`).
- `verify_c104a_v2.py`: Independent Verifier V2 (pure `int` pairs with **no `fractions` import** and **no `math` import**, Euclidean GCD, Bernstein-basis positivity, 16-term $e$, 14-term $\ln$, zero float, zero `ast.Div`, zero `assert`, zero shared helper names with V1 outside `main()`).
- `audit_verifiers_ast.py`: AST and hygiene auditor enforcing zero floats, zero `ast.Div`, zero `assert`, zero `fractions` in V2, zero shared non-`main` definitions, LF-only line endings, and zero non-ASCII dashes.
- `test_negative_controls.py`: 28 hostile planted-error negative controls; every mutation must be rejected by both V1 and V2 under `python -B -O -I -S`.
- `crosscheck_mpmath_80.py`: 100-digit primitive and 85-digit algebraic/checkpoint cross-check using `mpmath`.
- `PROOF.md`: Complete self-contained mathematical proof.
- `SHA256SUMS.txt`: Exact SHA-256 manifest of all repository files.
- `CITATION.cff` and `LICENSE`: Citation metadata and MIT license.

## Reproducing All Verification Gates

All primary verification gates require only Python 3 standard library and run under strict isolation (`-B -O -I -S`):

```bash
python -B -O -I -S audit_verifiers_ast.py
python -B -O -I -S verify_c104a_v1.py c104a_certificate.json
python -B -O -I -S verify_c104a_v2.py c104a_certificate.json
python -B -O -I -S verify_c104a_v1.py tir2026_v3_control.json
python -B -O -I -S verify_c104a_v2.py tir2026_v3_control.json
python test_negative_controls.py
python crosscheck_mpmath_80.py
```

## License

MIT License (see `LICENSE`).
