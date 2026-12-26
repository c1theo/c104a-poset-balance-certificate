# Proof of the Lower Bound $C_{104} > 1921/6250 = 0.30736$ on the Balance Constant of Finite Posets

## 1. Main Theorem

**Theorem 1.** Let $P$ be any finite poset that is not a chain, and let $f$ be a uniformly random linear extension of $P$. Then there exist incomparable elements $x, y \in P$ such that

$$\frac{1921}{6250} < \Pr[f(x) < f(y)] < \frac{4329}{6250}.$$

Equivalently, the balance constant $C_{104} = \inf_P \delta(P)$ of the $1/3$-$2/3$ conjecture satisfies

$$C_{104} > \frac{1921}{6250} = 0.30736.$$

This improves the prior lower bound $30729/100000 = 0.30729$ ([Tir2026-104a-v3]) by $+7/100000 = +0.00007$ (a 7x larger advance than v3's $+1/100000$ step over v2) and improves [Gu2026]'s $6141/20000 = 0.30705$ by $+31/100000 = +0.00031$.

## 2. Literature Inputs (`OneThird.Inputs`)

The proof uses strictly the exact same seven literature axioms (`OneThird.Inputs`) as [Gu2026] and [Tir2026-104a-v1/v2/v3], with zero new unproved assumptions:

1. **Kahn-Saks (`KahnSaks` [KS84, Thm. 2.5]):** Log-concavity $N_j^2 \ge N_{j-1} N_{j+1}$ ($j \ge 2$) for counts $N_j$ of extensions with $f(y) - f(x) = j$ when $y \not\prec x$.
2. **Boundary log-concavity (`BCBoundary` [BC26, Lem. 6.5]):** $p(b_2 - b_1) \le b_1^2$ for incomparable $x, y$.
3. **Waiting-time bound (`BC63` [BC26, Lem. 6.3]):** $w_x \le \mu_x = 1/p_x$.
4. **Ideal deletion (`BC81` [BC26, Lem. 8.1]):** Deleting a maximal element $c$ of an ideal $J$ does not decrease $\rho_J(T)$ for $T \subseteq J \setminus \{c\}$.
5. **Insertion after an ideal (`BC122` [BC26, Lem. 12.2]):** $b_0 \mathbb{E}[\min(N, L) \mid C] \le \Pr[L < N \mid C]$ and $\mathbb{E}[1 - (1 + b_0)^{-N} \mid C] \le \Pr[L < N \mid C]$.
6. **Conditional first slot (`BC123` [BC26, Lem. 12.3]):** Superset-closed event first-slot probability is at least $p_y$.
7. **Ideal monotonicity (`BC152` [BC26, Lem. 15.2], called Lemma 2.5 in [Gu2026]):** For ideals $J \subseteq K$ and $i \notin K$ with $D_i \subseteq J$, $\pi_i(J) \le \pi_i(K) \le (1 + |K \setminus J|) \pi_i(J)$.

Assume for contradiction that $P$ is a finite non-chain poset satisfying Hypothesis $(H)$ with $q = 1921/6250 = 0.30736$, i.e., for every incomparable pair $x, y$, $\min(\Pr[x \triangleleft y], \Pr[y \triangleleft x]) \le q$. Put $c = 1 - q = 4329/6250$, $Q = q/c = 1921/4329$, and $L_0 = 1 - 2Q = 487/4329$.

## 3. Overview of the Six Structural Tightenings

All six quantitative strengthenings follow purely algebraically from `OneThird.Inputs` and the framework of [Gu2026]:

### 3.1 Exact Convex-$G(\ell)$ Monotone Step Envelopes for $w(e)$ and $C(e)$ (Section 3 & Lemma 4.4)
Let $d_{\min} = \frac{5}{2} - \frac{11}{2} q = 10119/12500 = 0.80952$. For any incomparable pair $(a, b)$ with height gap $d = d_{\min} + e$ and parameter $\ell \ge 1$ satisfying $\max_k L_k(\ell) \le d$ (and $L_0(\ell) \le d$ when $\ell \le 2$):
- By [Gu2026, eq. (3.5)] and the $j=2$ bound $b_2 \le (1-p)/2$, $w(d) - d$ is bounded above by an increasing function of $d$ for every $(\eta, j, v)$:
  $$w(d) \le \frac{1}{1 - \eta} + \frac{d}{\eta} + \frac{G_{j,v}(\ell)}{\eta}, \qquad G_{j,v}(\ell) = \left(\ell + \frac{1}{2} - v\right)\left(1 + \frac{1}{\ell}\right)^j + \frac{v^2}{2}\frac{(1 + 1/\ell)^j}{\ell + 1}.$$
  For $v \le 1/2$, expanding $(1 + 1/\ell)^j = \sum_{r=0}^{j} \binom{j}{r} \ell^{-r}$ shows that every term of $G_{j,v}(\ell)$ has a nonnegative coefficient and exponent $1$ or $\le 0$, and $\frac{v^2}{2} \frac{(1 + 1/\ell)^j}{\ell + 1}$ is a product of positive decreasing convex functions on $(0, \infty)$. Therefore $G_{j,v}(\ell)$ is strictly convex on $(0, \infty)$ for all $v \le 1/2$, so on any interval $\ell \in [\ell_a, \ell_b]$ we have the exact wrapping-free endpoint bound $\max_{\ell \in [\ell_a, \ell_b]} G_{j,v}(\ell) = \max(G_{j,v}(\ell_a), G_{j,v}(\ell_b))$.
- By [Gu2026, Lemma 4.3, eq. (4.6)], for every integer $k \ge 1$ and $\nu \in [0, 1]$, $q\ell - \mathbb{E}[B] \le (1+\nu)d + C_k(\ell) + \nu H_k(\ell)$, which is also increasing in $d$.

We certify a 166-row exact monotone rational step table $(e_r, U_{\mathrm{ub}}(e_r), C_{\mathrm{ub}}(e_r))$ on $e \in (0, 0.72]$ (step $0.005$ on $[0, 0.10]$, $0.0025$ on $[0.10, 0.38]$, and $0.01$ on $[0.38, 0.72]$) directly from eq. (3.5) and eq. (4.6) over an exact $\ell$-interval partition, plus bounded-$e$ linear envelopes on $[0, 0.39]$ (for global $2x_{\max}$), $[0, 0.90]$ (for $w$), and $[0, 1.68]$ (for $C$ covering all $4 \le j \le 8$ without needing a separate $j = 8$ fallback).

### 3.2 Unified Concave $F_4$ Tangent, Exact $U_j$ Difference Bound, and Adaptive Box Prover (Global Prop. 4.1 & Local Prop. 4.2)
For any $4 \le j \le 8$ with $F_j > 0$, [Gu2026, (4.12)] gives
$$F_j \le q \frac{A_j - c_{E,4} E_{j-1}}{D_j - d_{E,4} E_{j-1}}$$
where $A_j = U_{0,4} + \frac{1}{2} U_{1,4}((j+1)x_{\max} + \varepsilon) - (j-1)d_{\min} - \tau$, $D_j = (U_{0,4} - c_{0,4}) + \frac{1}{2} U_{1,4}((j+1)x_{\max} + \varepsilon) - G_4(j x_{\max} + \varepsilon)$, $c_{E,4} = \frac{1}{2} U_{1,4} + 1$, and $d_{E,4} = \frac{1}{2} U_{1,4} - G_4 > 0$.

Since $\frac{1}{2} U_{1,4} x_{\max} < d_{\min}$ and $(\frac{1}{2} U_{1,4} - G_4) x_{\max} > 0$, $A_j$ decreases strictly with $j$ and $D_j$ increases strictly with $j$, so $F_j(E) \le F_4(E)$ for all $4 \le j \le 8$. Moreover, whenever $c_{E,4} D_4 > d_{E,4} A_4$, $F_4(E)$ is strictly concave on $[0, A_4/c_{E,4}]$, so for any tangent point $E_0 \in [0, A_4/c_{E,4}]$ with
$$f_{4,0} = q \frac{A_4 - c_{E,4} E_0}{D_4 - d_{E,4} E_0}, \qquad s_4 = q \frac{c_{E,4} D_4 - d_{E,4} A_4}{(D_4 - d_{E,4} E_0)^2} > 0.32,$$
we have $F_j(E_{j-1}) \le f_{4,0} + s_4(E_0 - E_{j-1})$ for all $4 \le j \le 8$. Combining with $F_i \le 0.32 e_i \le s_4 e_i$ for $4 \le i < j$ cancels $E_{j-1}$ identically:
$$\sum_{i=4}^{j} (F_i)_+ \le s_4 (E_{j-1} - E_3) + f_{4,0} + s_4(E_0 - E_{j-1}) = f_{4,0} + s_4 (E_0 - E_3).$$
This holds simultaneously for all cases ($j \le 2$, $j = 3$, and $4 \le j \le 8$) because $\sum_{i \ge 4}(F_i)_+ \le (f_{4,0} + s_4(E_0 - E_3))_+$. Moreover, by [Gu2026, p. 15 and eq. (2.3)], applying Proposition 3.1 to both adjacent pairs $(a, a+1)$ and $(a-1, a)$ (or $w_1 = h_1 = d_m$ when $a = 1$) gives the unconditional bound $U_j = u_j - d_j \le \min(U_{\mathrm{ub}}(e_j), U_{\mathrm{ub}}(e_{j+1}) + e_{j+1} - e_j)$ for all $e_j, e_{j+1} \ge 0$ (applied directly to $U_2$ and $U_3$ inside every 2D/3D box). Using the certified 166-row monotone table $(U_{\mathrm{ub}}, C_{\mathrm{ub}})$ and an 8-piece kink-free upper envelope $B_*(x)$, an exact adaptive rational box subdivision certifies:
- **Global Proposition 4.1:** $B_*(x) + (F_2)_+ + (F_3)_+ + (f_{4,0} + s_4(E_0 - x - y - z))_+ < M_{\mathrm{global}}$ over all feasible $(x, y, z)$, reducing the global displacement bound to $M < 89/125 = 0.712$ (vs $0.718$ in [Tir2026-104a-v3] and $0.782$ in [Gu2026]).
- **Local Proposition 4.2:** $\widehat{B}(x) + (F_2)_+ + (F_3)_+ + (f_{4,0} + s_4(E_0 - x - y - z))_+ < \delta_0$ over all feasible $(y, z)$ on every $x$-segment $[x_l, x_r]$ covering $[x_{\min}, x_{\max,\ell}]$.

In Local Proposition 4.2, we also apply all four valid upper bounds on $q\ell - \mathbb{E}[B] - \tau$ (namely $q\ell - \mathrm{EB}_{\min} - \tau$, $d + C_k(\ell) - \mathrm{PB1}_{\min} - \tau$, $d + C_k(\ell) - \tau$, and $2d + C_k(\ell) + H_k(\ell) - \tau$) and both valid upper bounds on $q\ell - c - \tau - \Pr[B > 1]$ (namely $q\ell - c - \tau - \mathrm{PB1}_{\min}$ and $d + q\ell + H_k(\ell) - c - \tau$) across **all** $\ell \ge 1$, eliminating the artificial $\ell \le 2.10$ restriction on $\mathrm{PB1}_{\min}$ and $\mathrm{EB}_{\min}$.

### 3.3 Split $K_3 = 4$ Truncation & Exact Quadratic Convexity Deficit (Section 6.1, Steps 8-13)
In [Gu2026, Step 10], the three prefixes `123`, `213`, `132` (each of probability $s C'$, with conditional rank $N \ge 2$ and $\Pr[N = i \mid \text{prefix}] \cdot C' \le C a (1-u)^{i-2}$ for $i \ge 2$) are shifted from truncation $7$ to truncation $6$, adding $3(C a S_5(u) - C')$. Shifting these same three prefixes one additional step from truncation $6$ to truncation $5$ ($N \ge 5 - \sum_{i=2}^{4}(5-i)\mathbf{1}\{N = i\}$) adds another $3(C a S_4(u) - C')$, where $S_4(x) = \sum_{i=0}^{3}(1-x)^i = 4 - 6x + 4x^2 - x^3$.

Using $C' \le \alpha - F$, the terms $7\alpha - 6C' - 6F$ simplify cleanly to $\alpha$, yielding:
$$2\rho R_6(h, U) + \alpha - 15(W - aL) - C a K_{1,4}(U) \le J^*,$$
where
$$K_{1,4}(x) = G_5(x) - 3S_5(x) - 3S_4(x) = -12 + 28x - 27x^2 + 12x^3 - 2x^4.$$
Its second derivative is $K_{1,4}''(x) = -54 + 72x - 24x^2 = -6(3 - 2x)^2 \le 0$ on all of $\mathbb{R}$, so $K_{1,4}$ is globally concave and lies strictly below its tangent $m_0 + m_1 x$ at any $x_0 \in [0, 1]$ (certified by exact polynomial positivity on $[0, x_0]$ and $[x_0, 1]$).

Four exact safeguards are explicitly enforced by both verifiers across Steps 8-13:
1. On `a_lo == "a0"` branches, from Step 8 we have $a \ge 2 - h - (Q - b_{\mathrm{lo}})/(2 Q h)$. Whenever $Q - b_{\mathrm{lo}} > 2 Q h_r^2$ (checked explicitly), the right side is strictly increasing in $h$ on $[h_l, h_r]$, yielding the exact uniform lower bound $a \ge a_{\mathrm{lo,sub}} := 2 - h_l - (Q - b_{\mathrm{lo}})/(2 Q h_l)$ valid even for $a < a_0(h)$.
2. In Step 11, $\frac{d}{d\beta'}(W - a L) \ge \min(\mathrm{prd}_{\mathrm{lo}}, a_{\mathrm{lo,sub}}(1 + h_l))$ whenever $\mathrm{prd}_{\mathrm{lo}} + a_{\mathrm{lo,sub}} > 0$ (checked explicitly), remaining valid across the full upper tail $h \le 0.295$.
3. Whenever $K_3 = 4$ is selected on a branch, $a_{\mathrm{lo}}$ must be an explicit rational $\ge a_0$ on $[h_l, h_r]$ (so $\bar{a} = \max(a, a_0) = a$ identically), and $L_0 > Q h_r$ is verified so $U \ge (1 - h)(L_0 - C)/C > 0$ and $K_{1,4}(U) \ge K_{1,4}(0) = -12$ in the Step 11 $\beta'$-derivative lower bound.
4. For the concavity check of $B(a)$ on $[a_{\mathrm{lo}}, a_{\mathrm{hi}}]$ in Steps 12-13, the second derivative satisfies
   $$B''(a) = 2\Big(C \cdot m_1 \cdot \nu - 70 \cdot C \cdot \nu^2\Big) \le 2 C \nu (m_1 - 70\nu)_+ \le 2 Q h_r \cdot \frac{m_1^2}{280}$$
   when $70 \nu_{\mathrm{lo}} \le m_1$ (by completing the square $\nu(m_1 - 70\nu) \le m_1^2/280$). By the standard quadratic error bound on $[a_{\mathrm{lo}}, a_{\mathrm{hi}}]$ of width $w = a_{\mathrm{hi,ub}} - a_{\mathrm{lo}}$,
   $$\min_{a \in [a_{\mathrm{lo}}, a_{\mathrm{hi}}]} B(a) \ge \min\big(B(a_{\mathrm{lo}}), B(a_{\mathrm{hi}})\big) - \frac{1}{8} \left(\max B''\right) w^2 \ge \min\big(B(a_{\mathrm{lo}}), B(a_{\mathrm{hi}})\big) - \frac{Q h_r m_1^2 w^2}{1120}.$$
   When $70 \nu_{\mathrm{lo}} > m_1$, $B''(a) < 0$ everywhere and the penalty is $0$. This exact quadratic convexity deficit unlocks $K_3 = 4$ with $P_2$ on narrow high-$a$ branches with $< 2 \times 10^{-5}$ penalty.

### 3.4 Four New Pairwise-Disjoint Prefix Families in Dual Slack $S$, Exact 5D $\alpha$-Elimination & $(g, \rho)$-Centering (Step 14)
In [Gu2026, Step 14], the dual slack is $S = \sum_{\sigma} \Pr[\sigma] s_K(J(\sigma))$ where $U = \{1, 2, 3\}$, $A = \min(P \setminus \{1, 2, 3\})$, $\lambda_i = \pi_i(\{1, 2, 3\})$, $\lambda_4 = g$, and
$$s_K(J) = \sum_{i \in U \setminus J} \pi_i(J) - \sum_{i \in A \setminus J} (\lambda_i - \pi_i(J))_+ \ge 0.$$

Let $B_{12} = \min(P \setminus \{1, 2\}) \setminus \{3, 4\}$ (total mass $1 - h - \delta$ after $\{1, 2\}$) and $B_{13} = \min(P \setminus \{1, 3\}) \setminus \{2, 4\}$ (total mass $1 - (C' + F)/\alpha$ after $\{1, 3\}$, since $D_3 = \{1\}$ makes $\{1, 3\}$ an ideal). Every $i \in B_{12} \cup B_{13}$ satisfies $D_i \subseteq \{1, 2, 3\}$, hence $i \in A \setminus \{4\}$. By `BC152` (Lemma 2.5):
- For every ideal $J \supseteq \{1, 2, 4\}$ with $3 \notin J$: $\pi_3(J) \ge \pi_3(\{1, 2, 4\}) = a$, and for every $i \in B_{12}$, both $\lambda_i \ge \pi_i(\{1, 2\})$ and (if $i \notin J$) $\pi_i(J) \ge \pi_i(\{1, 2\})$, giving
  $$\sum_{i \in A \setminus J} (\lambda_i - \pi_i(J))_+ \le (1 - g) - (1 - h - \delta) = h + \delta - g,$$
  hence $s_K(J) \ge a - (h + \delta - g) = (g - h)(1 + \delta/h)$.
- For every ideal $J \supseteq \{1, 3, 4\}$ with $2 \notin J$: $\pi_2(J) \ge \pi_2(\{1, 3, 4\}) = Ca/F = gC'/F$, and for every $i \in B_{13}$, both $\lambda_i \ge \pi_i(\{1, 3\})$ and (if $i \notin J$) $\pi_i(J) \ge \pi_i(\{1, 3\})$, giving
  $$\sum_{i \in A \setminus J} (\lambda_i - \pi_i(J))_+ \le (1 - g) - \left(1 - \frac{C' + F}{\alpha}\right) = \frac{C' + F}{\alpha} - g,$$
  hence $s_K(J) \ge (C' + F)\left(\frac{g}{F} - \frac{1}{\alpha}\right)$.

Combining these with the prefix families already counted in [Gu2026] and [Tir2026-104a-v2/v3] (`14`, `134/143`, `124/214/142`, `124w/214w/142w` for $w \neq 3$), we add four pairwise-disjoint nonnegative contributions to $S/s$:
1. **Family 4 (`12w4`, `21w4` with $w \notin \{3, 4\}$):** Disjoint from all length-3 prefixes and from `124w/214w/142w` because entry 3 is $w \notin \{3, 4\}$. Probability $\ge 2 s h (\rho - C - C')$ by `BC152`, giving
   $$S_{\mathrm{fam4}} = 2(\rho - C - C')_+ (g - h)_+ (h + C'/\rho).$$
2. **Family 2 upgrade (`134`, `143` with $B_{13}$):** Improves $s_K(134)$ over [Gu2026]'s $gC'/F - (1-g)$ by $(1 - (C'+F)/\alpha)_+$, giving
   $$S_{\mathrm{fam2ex}} = 2 F \left(1 - \frac{C' + F}{\alpha}\right)_+.$$
3. **Family 2b (`134w`, `143w` with $w \neq 2$):** Probability $2 s (F - Ca) = 2 s (F - g C')_+$, giving
   $$S_{\mathrm{fam2b}} = 2(F - g C')_+ \left((C' + F)\left(\frac{g}{F} - \frac{1}{\alpha}\right)\right)_+.$$
4. **Family 1b (`14w` with $w \notin \{2, 3\}$):** Probability $s(\beta - C - F)_+$; by `BC152`, $\pi_2(J) + \pi_3(J) \ge (C+F)/\beta$, giving
   $$S_{\mathrm{fam1b}} = (\beta - C - F)_+ \left(\frac{C + F}{\beta} - (1 - g)\right)_+.$$
   Note that $(1-g)\beta - S_{\mathrm{fam1b}}(\beta)$ has derivative $2(1-g) - ((C+F)/\beta)^2 \ge 1 - 2g > 0$ (as $g < 1/2$) when $(C+F)/\beta \ge 1 - g$ and $1 - g > 0$ otherwise, so substituting $\beta \le \beta_{\max} = Q - 4C + 2h(C + C')$ remains exact.

Algebraically grouping $H_{\mathrm{base}}$ after substituting $\beta_{\max}$ gives
$$k_{C'}(h, g) = 2h(1-g) - 3(g-h)(1 + \mathrm{extra\_f}),$$
$$H_{\mathrm{base}} = (2-g)Q + \rho\big(h(-5 + 6g + k_{C'}) - 4g\big) + C' k_{C'} + 2(1-g)F - g\alpha.$$
Observe that $H_{\mathrm{new}} = H_{\mathrm{base}} - S_{\mathrm{fam4}} - S_{\mathrm{fam2ex}} - S_{\mathrm{fam2b}} - S_{\mathrm{fam1b}}$ is strictly decreasing in $\alpha$: $-g\alpha$ decreases, while both $S_{\mathrm{fam2ex}}$ and $S_{\mathrm{fam2b}}$ are non-decreasing in $\alpha$. Therefore $\alpha$ is eliminated analytically from the 6D box prover by evaluating at $\alpha_{\mathrm{eff}} = \max(\alpha_{\mathrm{lo}}, C' + F)$ (reducing to 5D $(h, \rho, g, C', F)$). Since $s \in [1/(1+Q), 1/(1+\rho)]$, the required bound $s H_{\mathrm{new}} < R := B_0 + Y_{\mathrm{eff}}(g_0 - g) + C_\xi(Q - \rho)$ holds for all $s$ in that interval if and only if both $H_{\mathrm{new}} - (1 + \rho) R < 0$ and $H_{\mathrm{new}} - (1 + Q) R < 0$; centering both $g = g_m + \Delta g$ and $\rho = \rho_m + \Delta \rho$ at each box midpoint certifies $H_{\mathrm{new}} - (1 + \rho) R < 0$ directly and, whenever $R_{\mathrm{lo}} < 0$ on a box, simultaneously certifies $H_{\mathrm{new}} - (1 + Q) R < 0$ (when $R_{\mathrm{lo}} \ge 0$, $(Q - \rho) R \ge 0$ implies $H_{\mathrm{new}} - (1 + Q) R \le H_{\mathrm{new}} - (1 + \rho) R < 0$ automatically).

Furthermore, on any branch with $a \ge a_{\mathrm{lo}} \ge a_0$:
- From [Gu2026, (6.14)], $m \ge a(2L - C) \ge a_{\mathrm{lo}}(2L_0 - Q h_r)$, giving $\alpha \le \alpha_{\mathrm{hi}, b} := \min(\alpha_{\mathrm{hi}}, Q - a_{\mathrm{lo}}(2L_0 - Q h_r))$.
- From $g = Ca/C'$ and $C' \le \alpha - F \le \alpha_{\mathrm{hi}, b} - a_{\mathrm{lo}} L_0$, we obtain the sharp lower bound
  $$g \ge g_{\min} := \max\!\left(h_l, \frac{\rho_{\min} h_l a_{\mathrm{lo}}}{\alpha_{\mathrm{hi}, b} - a_{\mathrm{lo}} L_0}\right).$$
- Since $C' = Ca/g$ and $Ca = gC' \le F$ (as `1342` extends `134`), $C' \le \min(\alpha - F, Ca_{\mathrm{hi}}/g, F/g, \rho - C)$.
- Since $s \in [1/(1+Q), 1/(1+\rho)]$, $s H_{\mathrm{new}} \le H_{\mathrm{new}}/(1+\rho)$ if $H_{\mathrm{new}} \ge 0$ and $s H_{\mathrm{new}} \le H_{\mathrm{new}}/(1+Q)$ if $H_{\mathrm{new}} < 0$.

### 3.5 Exact Coupled-$\xi$ Waiting-Time Cancellation & Contrapositive $x_{\min}$ (Step 14e)
Since $t = 1 - s \le q$ ($s \ge c = 1/(1+Q)$), $r = s\rho$, and $\xi = Q - \rho \ge 0$, Lemma 6.1 eq. (6.1) gives
$$h_1 \le 1 + t + \frac{\omega}{s} = 1 + (1 - s) + \frac{1 - s(1 + \rho)}{s} = 1 - s - \rho + \frac{1}{s}.$$
The right side is strictly decreasing in $s \ge c$, so at $s = c$:
$$h_1 \le 1 - c - (Q - \xi) + \frac{1}{c} = q + \frac{1 - q}{c} + \xi = 1 + q + \xi.$$
Subtracting from Step 13's $h_4 > 4 + \delta_0 + K_\xi \xi$ (with $K_\xi \ge 3$ verified on every branch) cancels $\xi$ cleanly:
$$w_4 = h_4 - h_1 > (4 + \delta_0 + K_\xi \xi) - (1 + q + \xi) = 3 + \delta_0 - q + (K_\xi - 1)\xi \ge 3 + \delta_0 - q.$$
We then certify $w(d_{\min} + x_{\min}) \le 3 + \delta_0 - q - 10^{-5}$ directly from eq. (3.5) over all compatible $\ell \ge 1$; by monotonicity of $w_{\max}(d)$, $w_4 > 3 + \delta_0 - q$ implies $x > x_{\min}$ by exact contrapositive.

### 3.6 Sharpened Length-4 Bounds for $\Pr[B > 1]$ and $\mathbb{E}[B]$ in Dual (4.3)
For $B = (T_5 - f(4))_+$ in [Gu2026, Step 14]:
- **If $2 \in D_5$:** $B \ge (f(2) - f(4))_+$. In addition to `14` (not followed by `2`, mass $s(\beta - C)$, $B \ge 2$), the disjoint prefix family `134w` ($w \neq 2$, mass $s(F - Ca)_+$) has $f(4) = 3, f(2) \ge 5 \implies B \ge 2$, and `143w` ($w \neq 2$, mass $s(F - Ca)_+$) has $f(4) = 2, f(2) \ge 5 \implies B \ge 3$. Thus
  $$\Pr[B > 1] \ge c\big(\beta - C + (F - C a)_+\big), \qquad \mathbb{E}[B] \ge c\big(2\beta - C + F + 2(F - C a)_+\big).$$
- **If $3 \in D_5$:** $B \ge (f(3) - f(4))_+$. On `14`, prefixes not starting `143` (mass $s(\beta - F)$) have $B \ge 2$, and `142w` ($w \neq 3$, mass $s C (1-a)$) has $B \ge 3$; on `124` and `214`, prefixes `124w` and `214w` ($w \neq 3$, mass $2sC(1-a)$) have $B \ge 2$, while `1243`, `2143` (mass $2sCa$) have $B \ge 1$. Thus
  $$\Pr[B > 1] \ge c\big(\beta - F + 2C(1-a)\big), \qquad \mathbb{E}[B] \ge c\big(2\beta - F + C(5 - 3a)\big).$$

## 4. Complete Machine Verification Architecture

Every inequality across Sections 3, 4 (Global and Local), 5, 6.1 ($|T| = 2$, 16 $h$-subintervals on $[0.209, 0.295]$, 67 $(h, a)$ branches), 6.2 ($|T| \ge 3, l \neq 5$), and 7 ($l \ge 6$) is stored in `c104a_certificate.json` as exact integer rational pairs `[num, den]` and independently verified by two zero-float, zero-`ast.Div`, zero-`assert`, pure-stdlib Python verifiers executed under `python -B -O -I -S`:

1. **`verify_c104a_v1.py`:** Exact `fractions.Fraction` arithmetic, Mobius polynomial positivity on $[l, r]$, 15-term Euler bound, 13-term `atanh` logarithm brackets, exact rational interval arithmetic, and adaptive box subdivision.
2. **`verify_c104a_v2.py`:** 100% independent pure-integer `(num, den)` arithmetic with **no `fractions` import** and **no `math` import**, Euclidean GCD, Bernstein-basis polynomial positivity on $[l, r]$, 16-term Euler bound, 14-term `atanh` logarithm brackets, and zero shared helper definitions with V1 outside `main()`.
3. **Positive control (`tir2026_v3_control.json`):** Both V1 and V2 independently verify the prior record $q = 30729/100000 = 0.30729$ ($M < 359/500 = 0.718$, 10 $h$-subintervals, 17 branches) under the exact same verification logic.
4. **AST audit (`audit_verifiers_ast.py`), 28 hostile negative controls (`test_negative_controls.py`), and 85/100-digit `mpmath` cross-check (`crosscheck_mpmath_80.py`):** All pass with zero warnings.

## References

- [KS84] J. Kahn and M. Saks, Balancing poset extensions, Order 1 (1984), 113-126.
- [BC26] M. Bai and S. H. Chan, A finite roadmap to the 1/3-2/3 Conjecture, hexagon:2612.01981v2, 2026.
- [Gu2026] A. Gu, The balance constant of finite posets exceeds 6141/20000, Zenodo (doi:10.5281/zenodo.25211222), 2026.
- [Tir2026-104a-v3] N. Tiruviluamala, Balance constant of finite posets lower bound C_104 > 30729/100000 (v3), GitHub certificate @ 7c9a9ed, 2026.
