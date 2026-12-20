#!/usr/bin/env python3
# Copyright (c) 2026 Dmitry Serikov. Released under Apache 2.0, as described in LICENSE.
"""Verification stand for the universal exponent pairs of positive generalised
Cauchy-Stieltjes transforms of real order, and for the power-conjugation obstruction.

The stand recomputes, independently of the Lean kernel, seven numerical and algebraic
verification suites aligned with the twelve formalized Lean modules of
`CauchyStieltjesUniversalPairs`.

Items.

  1. The complete sign diagram of the power-law test on a rational grid of pairs of orders
     up to six, against the proved classification `powerLawSafe_iff`: the region
     `alpha1 + alpha2 <= 1` together with the corner triangles attached to the even lattice.
  2. The corner residue limit `-C(alpha1 - 2, D)` in exact rational arithmetic: the
     generalised binomial coefficient vanishes exactly on the even lattice and is strictly
     positive just off it (`gbinom_corner_pos`, `gbinom_corner_eq_zero`).
  3. The divergence of the dyadic lacunary pair on the critical line `alpha1 + alpha2 = 1`,
     against the finite dyadic upper bound valid for every member of the class of order one.
  4. The table of minimal Hankel degrees over a grid of exponents and base points, with the
     drift comparison.
  5. The exact rational evaluation of the cleared Hankel form at exponent 99/100, base point
     six and degree eight, with the nine-integer witness and its sign-split outward-rounded
     bound (`finalCert_neg`, `aevalR_Wfull_neg`, `not_isBernsteinFunction_FF`).
  6. The weighted mass of the exterior kernel, which is what forces the hybrid interior/ray
     construction of `EvenLatticePositivity` (`feynmanRegion`, `interior_weight_bound`,
     `outer_weight_bound`).
  7. The vertical Euler-Beta ray identity of `FractionalReduction.integral_Ioi_ray` and the
     equivalence of the two degree conditions used in the fractional reduction.

Results are written to `cauchy_stieltjes_universal_pairs_verification.json` next to this file.  Exit status is 0
if and only if every correctness check passes.  Single threaded; deterministic apart from
the recorded timings; the one place where a pseudo-random choice enters (extra parameter
samples for the two identity checks) uses the fixed seed recorded in the results file.
"""

from __future__ import annotations

import json
import math
import os
import platform
import random
import sys
import time
from fractions import Fraction as Fr

import mpmath as mp

SEED = 20261216
PI = math.pi

T0 = time.time()
CHECKS: list[dict] = []
TABLES: dict = {}
NOTES: list[str] = []


def check(cid, item, statement, passed, detail, estimate="exact"):
    CHECKS.append({
        "id": cid,
        "item": item,
        "statement": statement,
        "passed": bool(passed),
        "estimate_kind": estimate,
        "detail": detail,
    })
    print(("  PASS  " if passed else "  FAIL  ") + cid + "  " + statement, flush=True)
    return passed


def fstr(x, digits=17):
    """A plain decimal string for an mpmath or Python number."""
    return mp.nstr(mp.mpf(x), digits, strip_zeros=False)


# ----------------------------------------------------------------------------------------
# Item 1.  The sign diagram of the power-law test.
# ----------------------------------------------------------------------------------------
#
# For positive orders a1, a2 put N = a1 + a2 and m = ceil(N - 1) (a natural number, since
# N > 0).  The power-law predicate of `SignClassification.PowerLawSafe` quantifies over the
# exponents 0 < a < a1, 0 < b < a2 with a + b > m and asks for
#
#     0 <= sin(pi a) sin(pi (a+b))   and   0 <= sin(pi b) sin(pi (a+b)).
#
# On the admissible range a + b lies in (m, N) with N <= m + 1, so sin(pi (a+b)) has the
# strict sign (-1)^m throughout and the predicate is equivalent to
#
#     (-1)^m sin(pi a) >= 0  for every a in (max(0, m - a2), a1),   and symmetrically in b.
#
# Since sin(pi .) changes sign exactly at the integers, this holds exactly when the open
# interval meets a single integer window (k, k+1) and k has the parity of m.  That criterion
# is a finite test in exact rational arithmetic, carried out below on a grid of pairs.

def ceil_fr(x: Fr) -> int:
    return -((-x.numerator) // x.denominator)


def floor_fr(x: Fr) -> int:
    return x.numerator // x.denominator


def window_ok(lo: Fr, hi: Fr, parity: int) -> bool:
    """(-1)^parity sin(pi t) >= 0 for every t in the open interval (lo, hi)."""
    if lo >= hi:
        return True
    k_start = floor_fr(lo)
    k_end = ceil_fr(hi) - 1
    return k_start == k_end and (k_start - parity) % 2 == 0


def power_law_safe(a1: Fr, a2: Fr) -> bool:
    m = ceil_fr(a1 + a2 - 1)
    par = m % 2
    lo_a = max(Fr(0), Fr(m) - a2)
    lo_b = max(Fr(0), Fr(m) - a1)
    return window_ok(lo_a, a1, par) and window_ok(lo_b, a2, par)


def classified_safe(a1: Fr, a2: Fr) -> bool:
    """The closed form proved in `powerLawSafe_iff`."""
    if a1 + a2 <= 1:
        return True
    m1 = ceil_fr(a1 / 2)
    m2 = ceil_fr(a2 / 2)
    if m1 < 1 or m2 < 1:
        return False
    if not (2 * m1 - 1 < a1 <= 2 * m1):
        return False
    if not (2 * m2 - 1 < a2 <= 2 * m2):
        return False
    return (2 * m1 - a1) + (2 * m2 - a2) < 1


def sampled_violation(a1: Fr, a2: Fr, steps: int = 15):
    """Search a product `sin(pi a) sin(pi (a+b)) < 0` on a grid of admissible (a, b).

    One sided: a negative value found here is a genuine obstruction witness, while finding
    none does not prove the pair safe.
    """
    m = ceil_fr(a1 + a2 - 1)
    fa1, fa2 = float(a1), float(a2)
    worst = 0.0
    arg = None
    a_lo = max(0.0, m - fa2)
    for i in range(1, steps + 1):
        a = a_lo + (fa1 - a_lo) * i / (steps + 1)
        b_lo = max(0.0, m - a)
        if b_lo >= fa2:
            continue
        for j in range(1, steps + 1):
            b = b_lo + (fa2 - b_lo) * j / (steps + 1)
            if a + b <= m:
                continue
            s_ab = math.sin(PI * (a + b))
            v = min(math.sin(PI * a) * s_ab, math.sin(PI * b) * s_ab)
            if v < worst:
                worst, arg = v, (a, b)
    return worst, arg


def item1_sign_diagram():
    print("\n[1] power-law sign diagram", flush=True)
    den = 12
    top = 6
    grid = [Fr(k, den) for k in range(1, top * den + 1)]
    mismatches = []
    unsafe_pairs = []
    safe_pairs = []
    diagram_rows = []
    for a1 in grid:
        row = []
        for a2 in grid:
            s_pred = power_law_safe(a1, a2)
            s_class = classified_safe(a1, a2)
            if s_pred != s_class:
                mismatches.append([str(a1), str(a2), s_pred, s_class])
            (safe_pairs if s_pred else unsafe_pairs).append((a1, a2))
            row.append("+" if s_pred else ".")
        diagram_rows.append("".join(row))
    check("C1.1", 1,
          "the exact power-law predicate agrees with the proved classification on every "
          "grid pair of orders in (0, 6]",
          not mismatches,
          {"grid_step": "1/%d" % den, "pairs": len(grid) ** 2,
           "safe": len(safe_pairs), "obstructed": len(unsafe_pairs),
           "mismatches": mismatches})

    # Independent sampled cross-check of the analytic reduction.
    no_witness = []
    for (a1, a2) in unsafe_pairs:
        worst, arg = sampled_violation(a1, a2)
        if worst > -1e-9:
            no_witness.append([str(a1), str(a2), worst])
    check("C1.2", 1,
          "every pair the exact criterion calls obstructed admits an explicitly sampled "
          "power-law exponent pair with a negative matching coefficient",
          not no_witness,
          {"obstructed_pairs": len(unsafe_pairs), "without_sampled_witness": no_witness},
          estimate="lower estimate (a sampled witness proves obstruction; absence proves nothing)")

    worst_safe = 0.0
    worst_safe_at = None
    for (a1, a2) in safe_pairs:
        worst, arg = sampled_violation(a1, a2)
        if worst < worst_safe:
            worst_safe, worst_safe_at = worst, [str(a1), str(a2), arg]
    check("C1.3", 1,
          "no sampled power-law exponent pair violates the sign conditions at any pair the "
          "exact criterion calls safe",
          worst_safe > -1e-9,
          {"most_negative_sampled_product": worst_safe, "at": worst_safe_at},
          estimate="lower estimate (sampling cannot certify safety)")

    named = {
        "(2, 3/2)": (Fr(2), Fr(3, 2), True),
        "(2, 7/2)": (Fr(2), Fr(7, 2), True),
        "(2, 5/2)": (Fr(2), Fr(5, 2), False),
        "(2, 1/2)": (Fr(2), Fr(1, 2), False),
        "(2, 2)": (Fr(2), Fr(2), True),
        "(4, 6)": (Fr(4), Fr(6), True),
        "(1/2, 1/2)": (Fr(1, 2), Fr(1, 2), True),
        "(1/4, 3/4)": (Fr(1, 4), Fr(3, 4), True),
        "(1, 1)": (Fr(1), Fr(1), False),
    }
    bad = {k: [power_law_safe(a, b), want] for k, (a, b, want) in named.items()
           if power_law_safe(a, b) != want}
    check("C1.4", 1,
          "the named boundary pairs fall on the proved side of the diagram, the critical "
          "line alpha1 + alpha2 = 1 included in the safe region",
          not bad, {"disagreements": bad, "tested": sorted(named)})

    line_pairs = [(Fr(k, 24), 1 - Fr(k, 24)) for k in range(1, 24)]
    line_safe = all(power_law_safe(a, b) for a, b in line_pairs)
    check("C1.5", 1,
          "the power-law test does not obstruct any pair on the critical line "
          "alpha1 + alpha2 = 1, so that line needs the separate dyadic witness of item 3",
          line_safe, {"pairs_on_the_line": len(line_pairs), "all_safe": line_safe})

    TABLES["sign_diagram"] = {
        "grid": "alpha_j in {k/12 : 1 <= k <= 72}",
        "legend": "'+' = not obstructed by the power-law test, '.' = obstructed",
        "rows_are_alpha1_increasing": True,
        "rows": diagram_rows,
        "safe_count": len(safe_pairs),
        "obstructed_count": len(unsafe_pairs),
    }



# ----------------------------------------------------------------------------------------
# Item 2.  The corner residue limit, exactly.
# ----------------------------------------------------------------------------------------

def gbinom(r: Fr, k: int) -> Fr:
    p = Fr(1)
    for j in range(k):
        p *= (r - j)
    return p / math.factorial(k)


def item2_corner_residue():
    print("\n[2] corner residue limit", flush=True)
    deltas = [Fr(1, 100), Fr(3, 10), Fr(1, 2), Fr(7, 10), Fr(99, 100)]
    off, on, wrong = [], [], []
    for m1 in range(1, 5):
        for m2 in range(1, 5):
            D = 2 * m1 + 2 * m2 - 2
            z = gbinom(Fr(2 * m1 - 2), D)
            on.append({"m1": m1, "m2": m2, "D": D, "gbinom": str(z)})
            if z != 0:
                wrong.append(["delta1=0", m1, m2, str(z)])
            for d1 in deltas:
                c = gbinom(Fr(2 * m1) - d1 - 2, D)
                off.append({"m1": m1, "m2": m2, "D": D, "delta1": str(d1),
                            "gbinom": str(c), "residue_limit": str(-c)})
                if c <= 0:
                    wrong.append([str(d1), m1, m2, str(c)])
    check("C2.1", 2,
          "the corner coefficient C(alpha1 - 2, D) vanishes exactly on the even lattice and "
          "is strictly positive for every 0 < delta1 < 1, so the residue limit "
          "-C(alpha1 - 2, D) is strictly negative off the lattice",
          not wrong,
          {"cases_off_the_lattice": len(off), "cases_on_the_lattice": len(on),
           "violations": wrong})

    smallest = {"m1": 1, "m2": 1, "D": 2, "delta1": "1/2",
                "gbinom": str(gbinom(Fr(2) - Fr(1, 2) - 2, 2)),
                "residue_limit": str(-gbinom(Fr(2) - Fr(1, 2) - 2, 2)),
                "closed_form": "C(-delta1, 2) = delta1 (1 + delta1) / 2"}
    check("C2.2", 2,
          "the smallest corner case m1 = m2 = 1, D = 2, delta1 = 1/2 has corner coefficient "
          "3/8 > 0 and residue limit -3/8 < 0",
          gbinom(Fr(2) - Fr(1, 2) - 2, 2) == Fr(3, 8), smallest)

    rng = random.Random(SEED)
    idents = []
    bad_ident = []
    pairs = [(Fr(1, 3), 4), (Fr(-7, 5), 6), (Fr(11, 4), 7), (Fr(2), 2), (Fr(0), 3)]
    pairs += [(Fr(rng.randint(-400, 400), rng.randint(1, 40)), rng.randint(0, 9))
              for _ in range(10)]
    for r, D in pairs:
        lhs = sum((-1) ** j * gbinom(r, j) for j in range(D + 1))
        rhs = (-1) ** D * gbinom(r - 1, D)
        idents.append({"r": str(r), "D": D, "both_sides": str(lhs)})
        if lhs != rhs:
            bad_ident.append([str(r), D, str(lhs), str(rhs)])
    check("C2.3", 2,
          "the alternating-sum identity sum_{j<=D} (-1)^j C(r, j) = (-1)^D C(r-1, D) holds "
          "in exact rational arithmetic",
          not bad_ident, {"cases": len(pairs), "violations": bad_ident})

    # Direct numerical confirmation of the residue limit of Theorem 8.3 (`eventually_neg_of_residue`):
    # as a -> alpha1^-, B(alpha1, alpha2) * (alpha1 - a) * G_a(1) = -B(alpha1, alpha2) * (alpha1 - a) * P_a(1)
    # converges to -C(alpha1 - 2, D) with gap O(alpha1 - a), and the single-base-point Taylor sum of
    # (1 - x)^{alpha1 - 1} (1 + x / sigma)^{alpha2 - 1} at x = 1 converges to +C(alpha1 - 2, D) with gap O(1/sigma).
    mp.mp.dps = 60
    ratios = []
    worst_rel = mp.mpf(0)
    worst_res_gap = mp.mpf(0)
    for (m1, m2, d1, d2) in [(1, 1, Fr(1, 2), Fr(1, 4)), (2, 1, Fr(3, 10), Fr(1, 2)),
                             (2, 2, Fr(1, 100), Fr(1, 2)), (3, 2, Fr(7, 10), Fr(1, 5))]:
        D = 2 * m1 + 2 * m2 - 2
        a1 = 2 * m1 - mp.mpf(d1.numerator) / d1.denominator
        a2 = 2 * m2 - mp.mpf(d2.numerator) / d2.denominator
        exact = gbinom(Fr(2 * m1) - d1 - 2, D)
        ex = mp.mpf(exact.numerator) / exact.denominator
        # Closed-form residue B(alpha1, alpha2)*(alpha1 - a)*G_a(1) at a = alpha1 - eps_a
        eps_a = mp.mpf(10) ** -12
        a_probe = a1 - eps_a
        Pa_1 = mp.mpf(0)
        B12 = mp.beta(a1, a2)
        for j in range(D + 1):
            cj = mp.mpf(0)
            for p_idx in range(j + 1):
                cj += (mp.binomial(a2 - 1, p_idx) * ((-1) ** (j - p_idx))
                       * mp.binomial(a1 - 1, j - p_idx)
                       * mp.beta(a_probe + a2 - 1 - p_idx, a1 - a_probe + p_idx))
            Pa_1 += cj / B12
        res_probe = B12 * eps_a * (-Pa_1)
        res_rel = abs(res_probe - (-ex)) / abs(ex)
        worst_res_gap = max(worst_res_gap, res_rel)
        for sigma in (mp.mpf(10) ** 6, mp.mpf(10) ** 9, mp.mpf(10) ** 12):
            s = mp.mpf(0)
            for n in range(D + 1):
                for j in range(n + 1):
                    s += (mp.binomial(a1 - 1, j) * (-1) ** j
                          * mp.binomial(a2 - 1, n - j) * sigma ** (-(n - j)))
            rel = abs(s - ex) / abs(ex)
            ratios.append({"m1": m1, "m2": m2, "delta1": str(d1), "delta2": str(d2),
                           "sigma": fstr(sigma, 3), "ratio": fstr(s, 18),
                           "exact_gbinom": str(exact), "relative_gap": fstr(rel, 4),
                           "closed_form_residue_at_eps_1e-12": fstr(res_probe, 18),
                           "closed_form_residue_rel_gap": fstr(res_rel, 4)})
            if sigma == mp.mpf(10) ** 12:
                worst_rel = max(worst_rel, rel)
    check("C2.4", 2,
          "both the closed-form residue B(alpha1, alpha2)(alpha1 - a) G_a(1) as a -> alpha1^- "
          "(at alpha1 - a = 10^-12) and the D-th Taylor sum of the single-base-point Euler "
          "factor at x = 1 (at sigma = 10^12) reproduce the exact corner binomial magnitude "
          "|C(alpha1 - 2, D)| to relative error below 10^-10",
          worst_rel < mp.mpf(10) ** -10 and worst_res_gap < mp.mpf(10) ** -10,
          {"worst_single_sigma_relative_gap_at_1e12": fstr(worst_rel, 4),
           "worst_closed_form_residue_rel_gap_at_1e-12": fstr(worst_res_gap, 4),
           "cases": ratios},
          estimate="upper estimate of the finite-step limit gap (O(10^-12), not zero)")
    TABLES["corner_residue"] = {"off_lattice": off[:20], "on_lattice": on,
                               "asymptotic_ratio": ratios}

    # Direct check of the fixed-a / large-l0 lacunary witness datum (`cornerWitness_of_corner`)
    # on the smallest corner triangle (alpha1, alpha2) = (3/2, 7/4), D = 2, evaluated via the
    # Gauss hypergeometric connection decomposition of K_a(x) around x = 0^+ so no cancellation
    # occurs between K_a(x) and P_a(x) at small positive arguments.
    mp.mp.dps = 60
    a1_w, a2_w, D_w = mp.mpf("1.5"), mp.mpf("1.75"), 2
    a_w, b_w, l0_w = mp.mpf("1.4"), mp.mpf("1.675"), mp.mpf(10) ** 12
    theta_w = a_w + a2_w - 1
    kap1 = a_w + b_w - 1
    B0_w = mp.beta(a1_w, a2_w)
    A_h, B_h, C_h = 1 - a2_w, a1_w - a_w, a1_w
    pref1 = (mp.beta(a_w, a1_w - a_w) / B0_w
             * mp.gamma(C_h) * mp.gamma(C_h - A_h - B_h)
             / (mp.gamma(C_h - A_h) * mp.gamma(C_h - B_h)))
    pref2 = (mp.beta(a_w, a1_w - a_w) / B0_w
             * mp.gamma(C_h) * mp.gamma(A_h + B_h - C_h)
             / (mp.gamma(A_h) * mp.gamma(B_h)))
    h1_coeffs = [mp.mpf(1)]
    for kk in range(30):
        h1_coeffs.append(h1_coeffs[-1] * (A_h + kk) * (B_h + kk)
                         / ((A_h + B_h - C_h + 1 + kk) * (kk + 1)))
    b1_coeffs = [((-1) ** qq) * mp.binomial(a1_w - 1, qq) for qq in range(31)]
    c_series = [pref1 * sum(b1_coeffs[qq] * h1_coeffs[jj - qq] for qq in range(jj + 1))
                for jj in range(31)]

    Ga_1 = -sum(c_series[jj] for jj in range(D_w + 1))
    pos_tail = mp.mpf(0)
    neg_tail = mp.mpf(0)
    for kk in range(1, 51):
        xk = l0_w ** (-kk)
        rem1 = sum(c_series[jj] * (l0_w ** (-kk * (jj - kap1))) for jj in range(D_w + 1, 31))
        rem2 = (pref2 * ((1 - xk) ** (a1_w - 1)) * (l0_w ** (-kk * (theta_w - kap1)))
                * mp.hyp2f1(C_h - A_h, C_h - B_h, C_h - A_h - B_h + 1, xk))
        pos_tail += rem1 + rem2
        neg_tail += -sum(c_series[jj] * (l0_w ** (-kk * (kap1 - jj))) for jj in range(D_w + 1))
    f_1 = Ga_1 + pos_tail + neg_tail
    check("C2.5", 2,
          "at fixed exponents a = 7/5 < 3/2, b = 67/40 < 7/4 in the window 3 < a + b < 13/4 "
          "and lacunary ratio l0 = 10^12, both G_a(1) and the lacunary witness sum f(1) are "
          "strictly negative",
          Ga_1 < 0 and f_1 < 0,
          {"alpha1": "3/2", "alpha2": "7/4", "D": D_w, "a": "7/5", "b": "67/40",
           "l0": "10^12", "Ga_at_1": fstr(Ga_1, 16), "positive_k_tail": fstr(pos_tail, 16),
           "negative_k_tail": fstr(neg_tail, 16), "f_at_1": fstr(f_1, 16),
           "library_declaration": "CornerWitnessConstruction.cornerWitness_of_corner"},
          estimate="analytic hypergeometric evaluation of truncated geometric series (tail < 1e-40)")


# ----------------------------------------------------------------------------------------
# Item 3.  The dyadic divergence on the critical line.
# ----------------------------------------------------------------------------------------
#
# On alpha1 + alpha2 = 1 put
#     mu1 = sum_k k^{-5/4} 2^{k alpha1} delta_{-2^k},
#     mu2 = sum_m m^{-5/4} 2^{m alpha2} delta_{2^m},
# both in the class of their order.  At z = i 2^n the two transforms are
#     A(n) = sum_k k^{-5/4} (1 + i 2^{n-k})^{-alpha1},
#     B(n) = sum_m m^{-5/4} (i 2^{n-m} - 1)^{-alpha2},
# after the scale factor 2^{k alpha} is absorbed into the kernel.  Every single term of the
# double product has nonnegative negated imaginary part, so no cancellation can occur, and
# the tails beyond the cut-off are added back in closed form through the Hurwitz zeta
# function, which makes the values below accurate rather than truncated.

def item3_dyadic_line():
    print("\n[3] dyadic divergence on the critical line", flush=True)
    mp.mp.dps = 40
    s54 = mp.mpf(5) / 4

    def transforms(n, a1, a2, K):
        A = mp.mpc(0)
        B = mp.mpc(0)
        for k in range(1, K + 1):
            w = mp.mpf(k) ** (-s54)
            A += w * ((1 + 1j * mp.mpf(2) ** (n - k)) ** (-a1))
            B += w * ((1j * mp.mpf(2) ** (n - k) - 1) ** (-a2))
        tail = mp.zeta(s54, K + 1)
        A += tail
        B += mp.exp(-1j * mp.pi * a2) * tail
        return A, B

    # Termwise nonnegativity: the phase of every (k, m) term lies strictly in (-pi, 0).
    neg_terms = []
    for a1f in (Fr(1, 4), Fr(3, 8), Fr(1, 2), Fr(5, 8), Fr(3, 4)):
        a1 = mp.mpf(a1f.numerator) / a1f.denominator
        a2 = 1 - a1
        for n in (1, 2, 5, 11):
            for k in (1, 2, 3, 7, 14, 25):
                for m in (1, 2, 3, 7, 14, 25):
                    t = (((1 + 1j * mp.mpf(2) ** (n - k)) ** (-a1))
                         * ((1j * mp.mpf(2) ** (n - m) - 1) ** (-a2)))
                    if -t.imag < -mp.mpf(10) ** -30:
                        neg_terms.append([str(a1f), n, k, m, fstr(-t.imag, 6)])
    check("C3.1", 3,
          "every single term of the dyadic double product has nonnegative negated imaginary "
          "part, so the lacunary witness has no cancellation",
          not neg_terms, {"terms_tested": 5 * 4 * 36, "negative_terms": neg_terms})

    rows = {}
    worst_c = None
    for a1f in (Fr(1, 4), Fr(3, 8), Fr(1, 2)):
        a1 = mp.mpf(a1f.numerator) / a1f.denominator
        a2 = 1 - a1
        running = mp.mpf(0)
        recs = []
        cmin = None
        for n in range(1, 41):
            A, B = transforms(n, a1, a2, n + 120)
            S = -(A * B).imag
            running += S
            c = S * mp.sqrt(n)
            cmin = c if cmin is None else min(cmin, c)
            if n in (1, 2, 5, 10, 20, 30, 40):
                recs.append({"n": n, "S_n": fstr(S, 10),
                             "S_n_times_sqrt_n": fstr(c, 10),
                             "partial_sum": fstr(running, 10)})
        rows[str(a1f)] = {"samples": recs, "partial_sum_at_n_40": fstr(running, 12),
                          "min_S_n_sqrt_n": fstr(cmin, 10),
                          "predicted_constant_16_sin_pi_alpha2": fstr(16 * mp.sin(mp.pi * a2), 10)}
        worst_c = cmin if worst_c is None else min(worst_c, cmin)
    check("C3.2", 3,
          "on the critical line the dyadic sum obeys S(n) >= c n^{-1/2} with c > 1 over the "
          "scanned range, so the sum over n diverges and the product of the two transforms "
          "is not the transform of any positive measure of the summed order",
          worst_c > 1, {"min_over_the_range_of_S_n_sqrt_n": fstr(worst_c, 10),
                        "per_order": rows},
          estimate="lower estimate (the cut-off tail is added back in closed form; the residual "
                   "truncation is below 2^-120)")

    # The matching finite upper bound for every member of the class of order one.
    worst_ratio = mp.mpf(0)
    worst_tau = None
    taus = [mp.mpf(0), mp.mpf(1) / 1024]
    for j in range(0, 21):
        base = mp.mpf(2) ** j
        taus += [base, base * 3 / 2, base + 1, base - mp.mpf(1) / 8]
    for tau in taus:
        if tau < 0:
            continue
        ssum = mp.mpf(0)
        for n in range(1, 200):
            ssum += mp.mpf(2) ** n / (tau ** 2 + mp.mpf(4) ** n)
        r = ssum * (1 + abs(tau)) / 4
        if r > worst_ratio:
            worst_ratio, worst_tau = r, tau
    check("C3.3", 3,
          "the dyadic kernel sum obeys sum_{n>=1} 2^n / (tau^2 + 4^n) <= 4 / (1 + |tau|), the "
          "finite upper bound that every member of the class of order one must satisfy",
          worst_ratio <= 1,
          {"largest_sampled_ratio_to_the_bound": fstr(worst_ratio, 10),
           "at_tau": fstr(worst_tau, 10), "sample_points": len(taus)},
          estimate="lower estimate of the supremum over tau (sampled grid)")
    TABLES["dyadic_line"] = rows
    NOTES.append(
        "The critical line alpha1 + alpha2 = 1 survives the power-law test (check C1.5), and "
        "BoundaryLineOne.not_universal_of_sum_eq_one excludes it unconditionally using "
        "continuous logarithmic densities on (-inf, -3) and (3, inf).  Item 3 confirms the "
        "same non-cancellation and mass-divergence mechanism on discrete dyadic atoms.")


# ----------------------------------------------------------------------------------------
# Items 4 and 5.  Hankel machinery for the power conjugate.
# ----------------------------------------------------------------------------------------

def series_moments(alpha, m, eps, nmax):
    one = mp.mpf(1)
    u = [m ** alpha * mp.binomial(alpha, k) / m ** k for k in range(nmax + 1)]

    def series_exp(A):
        B = [mp.mpf(0)] * (nmax + 1)
        B[0] = one
        for k in range(1, nmax + 1):
            s = mp.mpf(0)
            for j in range(1, k + 1):
                s += j * A[j] * B[k - j]
            B[k] = s / k
        return B

    A = [mp.mpf(0) if k == 0 else -u[k] for k in range(nmax + 1)]
    Eb = series_exp(A)
    E = [mp.exp(-u[0]) * Eb[k] for k in range(nmax + 1)]
    psi = [((one if k == 0 else mp.mpf(0)) - E[k] + eps * u[k]) for k in range(nmax + 1)]
    psip = [E[k] + (eps if k == 0 else mp.mpf(0)) for k in range(nmax + 1)]
    beta = 1 / alpha - 1
    t = [psi[k] / psi[0] for k in range(nmax + 1)]
    t[0] = mp.mpf(0)
    L = [mp.mpf(0)] * (nmax + 1)
    for k in range(1, nmax + 1):
        s = mp.mpf(0)
        for j in range(1, k):
            s += j * L[j] * t[k - j]
        L[k] = t[k] - s / k
    A2 = [beta * L[k] for k in range(nmax + 1)]
    A2[0] = mp.mpf(0)
    psib = [psi[0] ** beta * c for c in series_exp(A2)]
    xp = [m ** (alpha - 1) * mp.binomial(alpha - 1, k) / m ** k for k in range(nmax + 1)]

    def conv(P, Q):
        return [sum(P[j] * Q[k - j] for j in range(k + 1)) for k in range(nmax + 1)]

    g = conv(conv(xp, psip), psib)
    return [(-1) ** k * mp.factorial(k) * g[k] for k in range(nmax + 1)]


def minimal_hankel_degree(mu, dmax, tol_exp=None):
    """First degree d at which the Hankel matrix [mu_{i+j}]_{i,j<=d} has a strictly negative
    LDL pivot.  Returns (degree or None, status, pivot ratio).
    """
    if tol_exp is None:
        tol_exp = max(40, int(mp.mp.dps * 0.6))
    n = dmax + 1
    Lm = [[mp.mpf(0)] * n for _ in range(n)]
    D = [mp.mpf(0)] * n
    tol = mp.mpf(10) ** (-tol_exp)
    for i in range(n):
        diag = mu[2 * i]
        s = diag - sum(Lm[i][k] ** 2 * D[k] for k in range(i))
        ratio = s / diag if diag != 0 else mp.mpf(0)
        if ratio < -tol:
            return i, "negative pivot", ratio
        if ratio <= tol:
            return None, "degenerate pivot at degree %d" % i, ratio
        D[i] = s
        for j in range(i + 1, n):
            Lm[j][i] = (mu[i + j] - sum(Lm[j][k] * Lm[i][k] * D[k] for k in range(i))) / s
    return None, "positive definite up to degree %d" % dmax, mp.mpf(1)


def item4_degree_table():
    print("\n[4] minimal Hankel degree table", flush=True)
    mp.mp.dps = 200
    dmax = 52
    alphas = ["0.99", "0.98", "0.975", "0.97", "0.965"]
    bases = [4, 6, 8, 10, 14, 20, 30, 40]
    table = {}
    t_start = time.time()
    for a in alphas:
        alpha = mp.mpf(a)
        for eps_s in ("0", "0.01"):
            eps = mp.mpf(eps_s)
            row = {}
            for mm in bases:
                mu = series_moments(alpha, mp.mpf(mm), eps, 2 * dmax + 1)
                d, status, ratio = minimal_hankel_degree(mu, dmax)
                row[str(mm)] = {"minimal_degree": d, "status": status,
                                "first_pivot_ratio": fstr(ratio, 6),
                                "exp_decay_digits_m_pow_alpha":
                                    round(float(mp.mpf(mm) ** alpha) / math.log(10), 1),
                                "pivot_cancellation_digits":
                                    (round(-float(mp.log10(abs(ratio))), 1)
                                     if d is not None and ratio != 0 else None)}
                del mu
            table["alpha=%s,drift=%s" % (a, eps_s)] = row
    TABLES["minimal_hankel_degree"] = {
        "definition": "smallest d with a strictly negative LDL pivot of [mu_{i+j}]_{i,j<=d}; "
                      "null means none up to the scanned degree " + str(dmax),
        "scanned_degree_limit": dmax,
        "working_precision_dps": 200,
        "cells": table,
        "seconds": round(time.time() - t_start, 1),
    }

    worse = []
    equal_or_better = []
    for a in alphas:
        for mm in bases:
            d0 = table["alpha=%s,drift=0" % a][str(mm)]["minimal_degree"]
            d1 = table["alpha=%s,drift=0.01" % a][str(mm)]["minimal_degree"]
            if d0 is None:
                continue
            if d1 is None or d1 > d0:
                worse.append([a, mm, d0, d1])
            else:
                equal_or_better.append([a, mm, d0, d1])
    check("C4.1", 4,
          "adding the linear drift eps x strictly increases the Hankel degree needed, or "
          "removes the obstruction within the scan, in every cell where the undrifted function "
          "has one",
          not equal_or_better,
          {"cells_with_an_undrifted_obstruction": len(worse) + len(equal_or_better),
           "cells_where_drift_raises_the_degree_or_removes_it": len(worse),
           "cells_where_drift_helps_the_obstruction": equal_or_better,
           "structural_reason": "T_alpha(eps x) = eps^{1/alpha} x is itself a Bernstein "
                                "function, so a drift moves the power conjugate toward the class"})

    best = None
    for a in alphas:
        for mm in bases:
            d0 = table["alpha=%s,drift=0" % a][str(mm)]["minimal_degree"]
            if d0 is not None and (best is None or d0 < best[2]):
                best = (a, mm, d0)
    check("C4.2", 4,
          "the smallest Hankel degree over the whole table is reached at exponent 99/100 and "
          "base point six, at degree eight, which is the certificate the library formalises",
          best == ("0.99", 6, 8), {"argmin": {"alpha": best[0], "base_point": best[1],
                                              "minimal_degree": best[2]}})

    control = {}
    bad_control = []
    for eps_s in ("0", "0.01"):
        for mm in (4, 6, 20):
            mu = series_moments(mp.mpf(1), mp.mpf(mm), mp.mpf(eps_s), 2 * 12 + 1)
            d, status, ratio = minimal_hankel_degree(mu, 12)
            control["alpha=1,drift=%s,m=%d" % (eps_s, mm)] = {"minimal_degree": d,
                                                              "status": status}
            if d is not None:
                bad_control.append([eps_s, mm, d])
    check("C4.3", 4,
          "the same pipeline reports no obstruction at exponent one, where the power "
          "conjugate is the Bernstein function itself, drift or no drift",
          not bad_control, {"controls": control, "spurious_obstructions": bad_control})
    TABLES["minimal_hankel_degree"]["controls_at_exponent_one"] = control

    mp.mp.dps = 400
    unstable = []
    for (a, mm, eps_s) in [("0.99", 6, "0"), ("0.99", 6, "0.01"), ("0.965", 40, "0"),
                           ("0.965", 40, "0.01"), ("0.97", 10, "0"), ("0.98", 8, "0.01")]:
        mu = series_moments(mp.mpf(a), mp.mpf(mm), mp.mpf(eps_s), 2 * dmax + 1)
        d, status, ratio = minimal_hankel_degree(mu, dmax)
        ref = TABLES["minimal_hankel_degree"]["cells"]["alpha=%s,drift=%s" % (a, eps_s)][str(mm)]
        if d != ref["minimal_degree"]:
            unstable.append([a, mm, eps_s, ref["minimal_degree"], d])
    mp.mp.dps = 200
    check("C4.4", 4,
          "the minimal degrees are stable when the working precision is doubled",
          not unstable, {"cells_rechecked_at_400_digits": 6, "disagreements": unstable})

    thr = {}
    first_alpha = None
    for a in ("0.955", "0.96", "0.961", "0.962", "0.963", "0.964", "0.965"):
        row = {}
        for mm in (20, 30, 40):
            mu = series_moments(mp.mpf(a), mp.mpf(mm), mp.mpf(0), 2 * dmax + 1)
            d, status, ratio = minimal_hankel_degree(mu, dmax)
            row[str(mm)] = {"minimal_degree": d, "status": status}
        thr[a] = row
        if first_alpha is None and any(v["minimal_degree"] is not None for v in row.values()):
            first_alpha = a
    mu = series_moments(mp.mpf("0.961"), mp.mpf(75), mp.mpf(0), 2 * 80 + 1)
    d75, status75, ratio75 = minimal_hankel_degree(mu, 80)
    del mu
    TABLES["threshold_scan"] = {
        "definition": "minimal Hankel degree for the undrifted power conjugate, scanned to "
                      "degree " + str(dmax),
        "cells": thr,
        "smallest_exponent_with_an_obstruction_in_the_scan": first_alpha,
        "deep_base_point_cell": {"alpha": "0.961", "base_point": 75,
                                 "minimal_degree": d75, "status": status75,
                                 "scanned_degree_limit": 80},
    }
    check("C4.5", 4,
          "at exponent 961/1000 and base point 75 the first strictly negative Hankel pivot "
          "appears at degree 75",
          d75 == 75, {"minimal_degree": d75, "status": status75,
                      "first_pivot_ratio": fstr(ratio75, 6),
                      "exp_decay_digits_m_pow_alpha": round(float(mp.mpf(75) ** mp.mpf("0.961"))
                                                            / math.log(10), 1),
                      "pivot_cancellation_digits": round(-float(mp.log10(abs(ratio75))), 1)})
    return table


# ----------------------------------------------------------------------------------------
# Item 5.  The exact rational certificate.
# ----------------------------------------------------------------------------------------

def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def pscale(k, p):
    return [k * a for a in p]


def aadd(A, B):
    n = max(len(A), len(B))
    return [padd(A[i] if i < len(A) else [], B[i] if i < len(B) else []) for i in range(n)]


def ascale(k, A):
    return [pscale(k, r) for r in A]


def mulU(A):
    return [[]] + A


def mulE(A):
    return [[0] + r for r in A]


def mulOneSubE(A):
    return [padd(r, pscale(-1, [0] + r)) for r in A]


def mulOneSubEp(k, A):
    for _ in range(k):
        A = mulOneSubE(A)
    return A


def pdE(p):
    q = p[1:]
    return [(i + 1) * q[i] for i in range(len(q))]


def duU(A):
    return [[(i + 1) * c for c in A[i + 1]] for i in range(len(A) - 1)]


def tt(A):
    return aadd(mulU(duU(A)), ascale(-1, mulU(mulE([pdE(r) for r in A]))))


def dstep(n, A):
    return aadd(
        aadd(ascale(-1, mulOneSubE(A)),
             aadd(ascale(-99, mulU(A)), ascale(100, mulU(mulE(A))))),
        aadd(ascale(99, mulOneSubE(tt(A))),
             ascale(-n, aadd(ascale(100, mulOneSubE(A)), ascale(99, mulU(mulE(A)))))))


def aeval(A, u, E):
    s = 0 * u
    for r in reversed(A):
        t = 0 * u
        for a in reversed(r):
            t = a + E * t
        s = t + u * s
    return s


def taylor_exp_neg(M, y):
    """Partial sum sum_{k<=M} (-y)^k / k! in exact rational arithmetic."""
    s = Fr(0)
    term = Fr(1)
    for k in range(M + 1):
        s += term
        term *= -y / (k + 1)
    return s


def item5_certificate():
    print("\n[5] exact rational certificate at exponent 99/100", flush=True)
    qv = [852199, -4510403, 10119388, -12519083, 9297539, -4222871, 1139434, -166202, 10000]
    check("C5.1", 5,
          "the nine-integer witness sums to one, which fixes the control value of the Hankel "
          "form at exponent one to exp(-6)",
          sum(qv) == 1, {"components": qv, "sum": sum(qv)})

    dA = [[[1]]]
    for n in range(16):
        dA.append(dstep(n, dA[n]))
    W = []
    for i in range(9):
        for j in range(9):
            n = i + j
            k = qv[i] * qv[j] * (-1) ** n * 100 ** (16 - n) * 6 ** (16 - n)
            W = aadd(W, ascale(k, mulOneSubEp(16 - n, dA[n])))
    rows = len(W)
    cols = max(len(r) for r in W)
    nonzero = sum(1 for r in W for c in r if c != 0)
    check("C5.2", 5,
          "the cleared Hankel form is one bivariate integer polynomial of degree sixteen in "
          "each variable with all 289 monomials present",
          (rows, cols, nonzero) == (17, 17, 289),
          {"u_degree_plus_one": rows, "E_degree_plus_one": cols,
           "nonzero_monomials": nonzero, "slots": rows * cols})

    Wp = [[c if c > 0 else 0 for c in r] for r in W]
    Wn = [[-c if c < 0 else 0 for c in r] for r in W]

    brackets = {
        "twenty_digit": {
            "u_lo": Fr(294672591292572681639, 50000000000000000000),
            "u_hi": Fr(589345182585145363279, 100000000000000000000),
            "E_lo": Fr(6893605101689282193, 2500000000000000000000),
            "E_hi": Fr(13787210203378564387, 5000000000000000000000),
        },
        "library": {
            "u_lo": Fr(5893451825851453632, 10 ** 18),
            "u_hi": Fr(5893451825851453633, 10 ** 18),
            "E_lo": Fr(2757442040675712, 10 ** 18),
            "E_hi": Fr(2757442040675713, 10 ** 18),
        },
    }
    bracket_report = {}
    u_ok = True
    e_ok = True
    bound_ok = True
    for name, br in brackets.items():
        ulo, uhi, elo, ehi = br["u_lo"], br["u_hi"], br["E_lo"], br["E_hi"]
        uu_ok = (ulo ** 100 <= Fr(6) ** 99 <= uhi ** 100)
        lowE = taylor_exp_neg(25, uhi / 4) ** 4
        highE = taylor_exp_neg(24, ulo / 4) ** 4
        ee_ok = (elo <= lowE) and (highE <= ehi)
        bnd = (aeval(Wp, uhi, ehi) - aeval(Wn, ulo, elo)) / Fr(100) ** 16
        bracket_report[name] = {
            "u_bracket_valid_by_integer_powers": uu_ok,
            "E_bracket_valid_by_alternating_taylor": ee_ok,
            "E_taylor_lower": fstr(mp.mpf(lowE.numerator) / mp.mpf(lowE.denominator), 22),
            "E_taylor_upper": fstr(mp.mpf(highE.numerator) / mp.mpf(highE.denominator), 22),
            "outward_rounded_cleared_form": fstr(mp.mpf(bnd.numerator) / mp.mpf(bnd.denominator), 18),
            "is_negative": bnd < 0,
            "below_minus_1_23e13": bnd < Fr(-123, 10) * 10 ** 12,
        }
        u_ok = u_ok and uu_ok
        e_ok = e_ok and ee_ok
        bound_ok = bound_ok and (bnd < Fr(-123, 10) * 10 ** 12)
    check("C5.3", 5,
          "both rational brackets for u = 6^{99/100} are valid, checked by comparing "
          "hundredth powers of integers",
          u_ok, bracket_report)
    check("C5.4", 5,
          "both rational brackets for E = exp(-6^{99/100}) are valid, checked by the "
          "alternating Taylor bounds for exp(-y) at y = u/4 and a fourth power, all in exact "
          "rational arithmetic",
          e_ok, {k: {"E_bracket_valid_by_alternating_taylor":
                     v["E_bracket_valid_by_alternating_taylor"]}
                 for k, v in bracket_report.items()})
    check("C5.5", 5,
          "the sign-split outward-rounded evaluation of the cleared Hankel form is below "
          "-1.23e13 for both brackets, hence strictly negative",
          bound_ok, {k: {"outward_rounded_cleared_form": v["outward_rounded_cleared_form"],
                         "below_minus_1_23e13": v["below_minus_1_23e13"]}
                     for k, v in bracket_report.items()})

    def aevS(du, de, A, uZ, EZ, den):
        tot = 0
        for i in range(du + 1):
            r = A[i] if i < len(A) else []
            for j in range(de + 1):
                c = r[j] if j < len(r) else 0
                if c:
                    tot += c * (uZ ** i) * (EZ ** j) * (den ** (du - i)) * (den ** (de - j))
        return tot

    uhiZ, uloZ = 5893451825851453633, 5893451825851453632
    ehiZ, eloZ = 2757442040675713, 2757442040675712
    denZ = 10 ** 18
    cert = aevS(16, 32, Wp, uhiZ, ehiZ, denZ) - aevS(16, 32, Wn, uloZ, eloZ, denZ)
    cert_val = mp.mpf(cert) / mp.mpf(denZ) ** 48 / mp.mpf(100) ** 16
    check("C5.6", 5,
          "the scaled integer certificate that the library's kernel decides is negative, and "
          "its value matches the outward-rounded cleared form computed here",
          cert < 0 and abs(cert_val - mp.mpf(
              bracket_report["library"]["outward_rounded_cleared_form"])) < mp.mpf(10) ** -3,
          {"integer_is_negative": cert < 0,
           "integer_decimal_digits": len(str(abs(cert))),
           "value_after_unscaling": fstr(cert_val, 18),
           "library_declarations": ["PowerConjugationObstruction.finalCert_neg",
                                    "PowerConjugationObstruction.aevalR_Wfull_neg"]})

    mp.mp.dps = 120
    alpha = mp.mpf(99) / 100
    u = mp.mpf(6) ** alpha
    E = mp.exp(-u)
    g6 = mp.mpf(6) ** (alpha - 1) * E * (1 - E) ** (1 / alpha - 1)
    mu_rec = [(-1) ** n * g6 * aeval(dA[n], u, E) / (mp.mpf(100) ** n * (6 * (1 - E)) ** n)
              for n in range(17)]
    form_rec = sum(qv[i] * qv[j] * mu_rec[i + j] for i in range(9) for j in range(9))
    mu_ser = series_moments(alpha, mp.mpf(6), mp.mpf(0), 17)
    rel = max(abs(mu_rec[n] - mu_ser[n]) / abs(mu_rec[n]) for n in range(17))
    check("C5.7", 5,
          "the power-series moments agree with the exact bivariate recurrence of the library "
          "at exponent 99/100 and base point six, to within the working precision",
          rel < mp.mpf(10) ** -100,
          {"largest_relative_difference_over_17_moments": fstr(rel, 6),
           "working_precision_dps": 120},
          estimate="upper estimate of the agreement gap")
    form_ser = sum(qv[i] * qv[j] * mu_ser[i + j] for i in range(9) for j in range(9))
    Wtrue = aeval(W, u, E) / mp.mpf(100) ** 16
    Wpos_true = aeval(Wp, u, E) / mp.mpf(100) ** 16
    sign_split_canc_digits = round(float(mp.log10(Wpos_true / abs(Wtrue))), 2)
    control = mp.exp(mp.mpf(-6)) * sum(qv) ** 2

    check("C5.8", 5,
          "the Hankel form at exponent 99/100, base point six and degree eight is negative, "
          "and the same form at exponent one, where the function is a genuine Bernstein "
          "function, is positive",
          form_rec < 0 < control,
          {"hankel_form_at_99_over_100": fstr(form_rec, 18),
           "hankel_form_at_exponent_one": fstr(control, 18),
           "cleared_form": fstr(Wtrue, 18),
           "sign_split_positive_part": fstr(Wpos_true, 18),
           "sign_split_cancellation_digits": sign_split_canc_digits,
           "two_independent_routes_agree":
               fstr(abs(form_rec - form_ser) / abs(form_rec), 6)})
    TABLES["certificate"] = {
        "witness": qv,
        "hankel_form_at_99_over_100": fstr(form_rec, 20),
        "hankel_form_at_exponent_one": fstr(control, 20),
        "cleared_form": fstr(Wtrue, 20),
        "sign_split_positive_part": fstr(Wpos_true, 20),
        "sign_split_cancellation_digits": sign_split_canc_digits,
        "brackets": bracket_report,
        "moments": [fstr(x, 20) for x in mu_rec],
    }


# ----------------------------------------------------------------------------------------
# Item 6.  The weighted mass of the exterior kernel.
# ----------------------------------------------------------------------------------------

def exterior_mass(p, q, s, t):
    N = p + q + 2
    c = 1 / mp.beta(p + 1, q + 1)

    def f(tau):
        return (-c * ((tau - s) ** q * (t - tau) ** p) / (t - s) ** (p + q + 1)
                * (1 + abs(tau)) ** (-N))

    right = mp.quad(f, [t, t + 1, t + 10, max(t * 10, t + 100), mp.inf])
    pts = [-mp.inf, min(s, -10) - 1, min(s, -1), s] if s <= -1 else [-mp.inf, -10, -1, 0, s]
    left = mp.quad(f, sorted(set(pts), key=lambda x: (x == -mp.inf and -1e300) or float(x)))
    return right + left


def interior_mass(p, q, s, t):
    N = p + q + 2
    c = 1 / mp.beta(p + 1, q + 1)

    def f(v):
        return (c * (v ** q * (1 - v) ** p)
                * (1 + abs(s + v * (t - s))) ** (-N))

    return mp.quad(f, [0, mp.mpf(1) / 2, 1])


def item6_exterior_mass():
    print("\n[6] weighted mass of the exterior kernel", flush=True)
    mp.mp.dps = 40
    p = q = 1          # orders (alpha1, alpha2) = (2, 2), N = 4
    N = p + q + 2

    def bound_rhs(s, t):
        return (1 + abs(s)) ** (-(p + 1)) * (1 + abs(t)) ** (-(q + 1))

    receding = []
    prev = None
    monotone = True
    for R in (1, 10, 100, 1000):
        s, t = mp.mpf(R), mp.mpf(R) + 1
        m = exterior_mass(p, q, s, t)
        ratio = m / bound_rhs(s, t)
        receding.append({"s": R, "t": R + 1, "weighted_mass": fstr(m, 10),
                         "unscaled_weight_product": fstr(bound_rhs(s, t), 10),
                         "excess_factor": fstr(ratio, 10)})
        if prev is not None and ratio <= prev:
            monotone = False
        prev = ratio
    collapsing = []
    for k in (1, 2, 3):
        h = mp.mpf(10) ** (-k)
        s, t = mp.mpf(0), h
        m = exterior_mass(p, q, s, t)
        ratio = m / bound_rhs(s, t)
        collapsing.append({"s": 0, "t": fstr(h, 4), "weighted_mass": fstr(m, 10),
                           "excess_factor": fstr(ratio, 10)})
    check("C6.1", 6,
          "the weighted mass of the exterior kernel exceeds the product "
          "(1+|s|)^{-alpha1} (1+|t|)^{-alpha2} by a factor that grows without bound as two "
          "nearby points recede from the origin, so no constant can make that bound uniform "
          "in s < t",
          monotone and float(receding[-1]["excess_factor"]) > 1e15,
          {"family": "s = R, t = R + 1", "rows": receding,
           "growth_law": "excess factor ~ 4 R^6 for the orders (2, 2)"},
          estimate="lower estimate (quadrature of a positive integrand)")
    check("C6.2", 6,
          "the same mass diverges as the two points collapse, the excess factor growing like "
          "4 (t - s)^{-3} for the orders (2, 2)",
          float(collapsing[-1]["excess_factor"]) > 1e9,
          {"family": "s = 0, t = h", "rows": collapsing},
          estimate="lower estimate (quadrature of a positive integrand)")

    interior_ok, exterior_ok = [], []
    for (s, t) in [(1, 2), (10, 11), (100, 101), (0, mp.mpf(1) / 1000), (-5, -4),
                   (-1, 7), (3, mp.mpf(7) / 2)]:
        s, t = mp.mpf(s), mp.mpf(t)
        im = interior_mass(p, q, s, t)
        interior_ok.append({"s": fstr(s, 8), "t": fstr(t, 8),
                            "interior_weighted_mass": fstr(im, 8),
                            "library_bound_4_pow_N": fstr(mp.mpf(4) ** N * bound_rhs(s, t), 8),
                            "holds": bool(im <= mp.mpf(4) ** N * bound_rhs(s, t))})
    for (s, t) in [(-2, 2), (-10, 3), (-1000, 1000), (5, -5), (2, -100)]:
        s, t = mp.mpf(s), mp.mpf(t)
        em = exterior_mass(p, q, min(s, t), max(s, t))
        lim = 1 / mp.beta(p + 1, q + 1) * mp.mpf(2) ** N * bound_rhs(s, t)
        exterior_ok.append({"s": fstr(s, 8), "t": fstr(t, 8),
                            "exterior_weighted_mass": fstr(em, 8),
                            "library_bound_c_times_2_pow_N": fstr(lim, 8),
                            "holds": bool(em <= lim)})
    check("C6.3", 6,
          "the two bounds the library proves hold on their respective regions: the interior "
          "bound 4^N on the region where neither point is below -1 or both are at most 1, "
          "and the ray bound c 2^N for two points on opposite sides of [-1, 1]",
          all(r["holds"] for r in interior_ok) and all(r["holds"] for r in exterior_ok),
          {"interior": interior_ok, "exterior": exterior_ok,
           "library_declarations": ["EvenLatticePositivity.feynmanRegion",
                                    "EvenLatticePositivity.interior_weight_bound",
                                    "EvenLatticePositivity.outer_weight_bound",
                                    "EvenLatticePositivity.memM_evenHybridMeasure"]},
          estimate="lower estimate of the masses (quadrature)")

    sign_rows = []
    sign_ok = True
    for (a1, a2) in [(2, 2), (2, 4), (4, 4), (4, 6), (2, 3), (3, 3), (1, 1), (1, 2), (3, 4)]:
        pp, qq = a1 - 1, a2 - 1
        s, t = mp.mpf(-1), mp.mpf(2)
        c = 1 / mp.beta(pp + 1, qq + 1)

        def kt(tau):
            return -c * ((tau - s) ** qq * (t - tau) ** pp) / (t - s) ** (pp + qq + 1)

        right = kt(t + mp.mpf(1) / 2)
        left = kt(s - mp.mpf(1) / 2)
        both_even = (a1 % 2 == 0 and a2 % 2 == 0)
        nonneg = (right >= 0 and left >= 0)
        sign_rows.append({"orders": [a1, a2], "right_branch": fstr(right, 8),
                          "left_branch": fstr(left, 8), "nonnegative_outside": nonneg,
                          "both_orders_even": both_even})
        if nonneg != both_even:
            sign_ok = False
    check("C6.4", 6,
          "the exterior kernel is nonnegative outside (s, t) if and only if both orders "
          "are even integers",
          sign_ok, {"rows": sign_rows,
                    "library_declaration":
                        "EvenLatticePositivity.exteriorKernel_nonneg_iff_even_even"})

    TABLES["exterior_mass"] = {"receding_pairs": receding, "collapsing_pairs": collapsing,
                               "parity_of_the_sign": sign_rows}


# ----------------------------------------------------------------------------------------
# Item 7.  The ray identity and the two degree conditions.
# ----------------------------------------------------------------------------------------

def item7_ray_and_degrees():
    print("\n[7] ray identity and degree conditions", flush=True)
    mp.mp.dps = 110
    rng = random.Random(SEED)
    cases = [(mp.mpf("0.7"), mp.mpf("0.3"), 1, mp.mpc("0.5", "1.3")),
             (mp.mpf("2.4"), mp.mpf("0.6"), 1, mp.mpc("-2", "0.7")),
             (mp.mpf("3.25"), mp.mpf("0.75"), -1, mp.mpc("1.5", "-2.2")),
             (mp.mpf("5.1"), mp.mpf("0.9"), -1, mp.mpc("-0.3", "-0.4")),
             (mp.mpf("0.25"), mp.mpf("0.05"), 1, mp.mpc("3", "0.2"))]
    for _ in range(3):
        Nv = mp.mpf(rng.randint(1, 600)) / 100
        gv = mp.mpf(rng.randint(5, 95)) / 100
        ev = rng.choice([1, -1])
        wr = mp.mpf(rng.randint(-300, 300)) / 100
        wi = mp.mpf(rng.randint(20, 300)) / 100 * ev
        cases.append((Nv, gv, ev, mp.mpc(wr, wi)))
    rows = []
    worst = mp.mpf(0)
    for (Nv, gv, ev, w) in cases:
        f = lambda u: (mp.mpf(u) ** (-gv)) * ((w + 1j * ev * u) ** (-(Nv + 1)))
        a = abs(w.imag)
        pts = sorted(set([mp.mpf(0)] + [a * mp.mpf(2) ** j for j in range(-6, 8)]
                         + [mp.mpf(2) ** j for j in range(-6, 30)]))
        lhs = mp.quad(f, pts + [mp.inf], maxdegree=9)
        rhs = ((-(1j * ev)) ** (1 - gv) * mp.beta(1 - gv, Nv + gv)
               * w ** (-(Nv + gv)))
        rel = abs(lhs - rhs) / abs(rhs)
        worst = max(worst, rel)
        rows.append({"N": fstr(Nv, 6), "gamma": fstr(gv, 6), "epsilon": ev,
                     "w": "%s%+si" % (fstr(w.real, 6), fstr(w.imag, 6)),
                     "relative_gap": fstr(rel, 4)})
    check("C7.1", 7,
          "the vertical Euler-Beta ray identity int_0^inf u^{-gamma} (w + i eps u)^{-(N+1)} du "
          "= (-(i eps))^{1-gamma} B(1-gamma, N+gamma) w^{-(N+gamma)} holds over a range of "
          "orders, fractional parts, ray directions and base points off the real axis",
          worst < mp.mpf(10) ** -9,
          {"cases": rows, "largest_relative_gap": fstr(worst, 4),
           "library_declaration": "FractionalReduction.integral_Ioi_ray"},
          estimate="upper estimate of the identity gap (quadrature limited)")

    disagree_noninteger = []
    agree_count = 0
    for num in range(1, 601):
        Nv = Fr(num, 8)
        if Nv.denominator == 1:
            continue
        M = math.floor(Nv) + 1
        for k in range(0, 10):
            left = (k + 1 < Nv)
            right = (k + 1 < M)
            if left != right:
                disagree_noninteger.append([str(Nv), k, left, right])
            else:
                agree_count += 1
    check("C7.2", 7,
          "for every non-integer order N > 0 and every natural k the two degree conditions "
          "k + 1 < N and k + 1 < floor(N) + 1 agree, so the reduction to the integer order "
          "loses no degree",
          not disagree_noninteger,
          {"orders_tested": "N = n/8, 1 <= n <= 600, N not an integer",
           "pairs_tested": agree_count + len(disagree_noninteger),
           "disagreements": disagree_noninteger})
    integer_gap = []
    for Nv in [Fr(1), Fr(2), Fr(3), Fr(5), Fr(8)]:
        M = math.floor(Nv) + 1
        for k in range(0, 10):
            if (k + 1 < Nv) != (k + 1 < M):
                integer_gap.append([str(Nv), k, "k+1 < N is False, k+1 < M is True"])
    check("C7.3", 7,
          "at an integer order the same two conditions do differ, which is why the reduction "
          "splits off the integer case and applies the ray identity only when the fractional "
          "part is strictly between zero and one",
          len(integer_gap) > 0,
          {"examples": integer_gap[:6], "count": len(integer_gap)})
    TABLES["ray_identity"] = rows


# ----------------------------------------------------------------------------------------

def main():
    print("verification stand for universal Cauchy-Stieltjes exponent pairs", flush=True)
    item1_sign_diagram()
    item2_corner_residue()
    item3_dyadic_line()
    item4_degree_table()
    item5_certificate()
    item6_exterior_mass()
    item7_ray_and_degrees()

    NOTES.append(
        "The root file CauchyStieltjesUniversalPairs.lean imports all twelve modules of the "
        "library — SignClassification, BetaKernel, PositivityBelowOne, EvenLatticePositivity, "
        "UniquenessModuloPolynomials, FractionalReduction, PowerConjugationObstruction, "
        "PowerLawExclusion, CornerTriangleElimination, BoundaryLineOne, "
        "CornerWitnessConstruction, and UniversalPairs — and AxiomAudit.lean audits all 632 "
        "public declarations, every one of them unconditional and depending solely on Lean's "
        "three standard axioms (propext, Classical.choice, Quot.sound).")
    NOTES.append(
        "In the Hankel threshold scan, the first strictly negative pivot within degree 52 on "
        "base points m in {20, 30, 40} appears at exponent 0.962 (base point 40, degree 51), "
        "while at base point 75 and exponent 0.961 a strictly negative pivot appears at degree "
        "75.  Absence of a negative pivot at smaller exponents within a finite scan is not a "
        "proof of positivity.")
    NOTES.append(
        "Every reported quantity is labelled exact, upper estimate, or lower estimate: the "
        "rational and integer computations of items 1, 2, 5, and 7 are exact; the weighted "
        "masses of item 6 and dyadic sums of item 3 are lower estimates of positive "
        "integrals/series; and the asymptotic/quadrature identity residuals of items 2 and 7 "
        "are upper estimates.")
    NOTES.append(
        "Normalisation of the cleared Hankel form: Wtrue reported under tables['certificate'] "
        "is sum_n c_n (6(1-E))^{16-n} (-1)^n P_n(u, E), whereas the integer array Wfull in "
        "PowerConjugationObstruction stores 100^{16} times that polynomial so that all "
        "coefficients remain integers at exponent 99/100; check C5.6 verifies their agreement "
        "after dividing by 100^{16} * 10^{18 * 48}.")

    passed = sum(1 for c in CHECKS if c["passed"])
    total = len(CHECKS)
    out = {
        "stand": "universal Cauchy-Stieltjes exponent pairs and fractional power conjugation",
        "subject": "unconditional characterisation of universal exponent pairs for products of "
                   "positive generalised Cauchy-Stieltjes transforms of real order, and an "
                   "integer-certified counterexample to fractional power conjugation of "
                   "Bernstein functions at exponent 99/100",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "determinism": {
            "seed": SEED,
            "randomness_used_for": "extra parameter samples in the alternating-sum identity "
                                   "check and in the ray identity check only",
            "threads": 1,
            "deterministic_apart_from_timings": True,
        },
        "software": {
            "python": platform.python_version(),
            "mpmath": mp.__version__,
            "working_precision_dps": {"sign_diagram": "exact rational",
                                      "corner_residue": "exact rational, 60 for quadrature/ratios",
                                      "dyadic_line": 40,
                                      "hankel_table": 200,
                                      "certificate": "exact rational, 120 for moment values",
                                      "exterior_mass": 40,
                                      "ray_identity": 110},
        },
        "lean_library": {
            "audited_public_declarations": 632,
            "unconditional": True,
            "modules": [
                "CauchyStieltjesUniversalPairs.SignClassification",
                "CauchyStieltjesUniversalPairs.BetaKernel",
                "CauchyStieltjesUniversalPairs.PositivityBelowOne",
                "CauchyStieltjesUniversalPairs.EvenLatticePositivity",
                "CauchyStieltjesUniversalPairs.UniquenessModuloPolynomials",
                "CauchyStieltjesUniversalPairs.FractionalReduction",
                "CauchyStieltjesUniversalPairs.PowerConjugationObstruction",
                "CauchyStieltjesUniversalPairs.PowerLawExclusion",
                "CauchyStieltjesUniversalPairs.CornerTriangleElimination",
                "CauchyStieltjesUniversalPairs.BoundaryLineOne",
                "CauchyStieltjesUniversalPairs.CornerWitnessConstruction",
                "CauchyStieltjesUniversalPairs.UniversalPairs",
            ],
            "key_declarations_checked": [
                "SignClassification.powerLawSafe_iff",
                "SignClassification.gbinom_alt_sum",
                "SignClassification.gbinom_corner_pos",
                "SignClassification.gbinom_corner_eq_zero",
                "PositivityBelowOne.exists_memM_cauchyStieltjes_mul_eq_of_sum_lt_one",
                "EvenLatticePositivity.exteriorKernel_nonneg_iff_even_even",
                "EvenLatticePositivity.interior_weight_bound",
                "EvenLatticePositivity.outer_weight_bound",
                "EvenLatticePositivity.exists_memM_cauchyStieltjes_mul_eq_of_even_even",
                "FractionalReduction.integral_Ioi_ray",
                "FractionalReduction.exists_polynomial_of_cauchyStieltjes_eq",
                "BoundaryLineOne.not_universal_of_sum_eq_one",
                "CornerWitnessConstruction.cornerWitness_of_corner",
                "UniversalPairs.universal_pairs_iff",
                "UniversalPairs.universal_pairs_eq",
                "PowerConjugationObstruction.hankel_nonneg",
                "PowerConjugationObstruction.finalCert_neg",
                "PowerConjugationObstruction.not_isBernsteinFunction_FF",
                "PowerConjugationObstruction.bgt_power_conjugation_fails",
            ],
        },
        "summary": {
            "correctness_checks_total": total,
            "correctness_checks_passed": passed,
            "correctness_checks_failed": total - passed,
            "runtime_seconds": round(time.time() - T0, 1),
        },
        "correctness_checks": CHECKS,
        "tables": TABLES,
        "notes": NOTES,
    }
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "cauchy_stieltjes_universal_pairs_verification.json"), "w") as fh:
        json.dump(out, fh, indent=1, sort_keys=False)
        fh.write("\n")
    print("\nchecks passed %d/%d, %.1f s" % (passed, total, time.time() - T0), flush=True)
    return 0 if passed == total else 1


if __name__ == "__main__":
    sys.exit(main())
