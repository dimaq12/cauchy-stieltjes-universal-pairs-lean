/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.PowerLawExclusion

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The critical line `α₁ + α₂ = 1`, and the real-order polynomial kernel

This module proves unconditionally that no pair of positive orders on the critical line
`α₁ + α₂ = 1` is universal (`not_universal_of_sum_eq_one`), and supplies the real-order companion
of the integer-order polynomial kernel lemma of `EvenLatticePositivity`.

## The critical line

The power-law witness of `PowerLawExclusion` cannot reach this line: at `α₁ + α₂ = 1` the
admissible exponents satisfy `a, b, a + b ∈ (0,1)`, all three sines `sin(πa)`, `sin(πb)`,
`sin(π(a+b))` are positive and *both* matching coefficients `A, B` come out positive, so the
homogeneous trial datum is a genuine positive measure and no sign contradiction can arise.  That
non-universality holds on `α₁ + α₂ = 1` via logarithmic-tail measures was established by
A. Gomilko and Yu. Tomilov, *On the theory of generalized Stieltjes transforms*, J. Anal. Math.
**155** (2025), 103–163 (Theorem 7.10 and Example 7.13).  The obstruction on this line is one of
**mass**, and the proof formalised here is an elementary self-contained one requiring no
Stieltjes–Perron or Kac–Krein inversion theorem.

Put, with `0 < α₁, α₂` and `α₁ + α₂ = 1`,

```
μ₁(ds) = 1_{s < -3} |s|^{α₁-1} (log|s|)^{-5/4} ds,   μ₂(dt) = 1_{t > 3} t^{α₂-1} (log t)^{-5/4} dt,
```

which lie in `M⁺_{α₁}(ℝ)` and `M⁺_{α₂}(ℝ)` because `∫^∞ du / (u log^{5/4} u) < ∞` (`lineMeasure`,
`negMeasure`, `memM_lineMeasure`, `memM_negMeasure`).  On the positive imaginary axis `z = iy` the
*phase of every single term* of the double integral is
`arg((iy - s)^{-α₁}(iy - t)^{-α₂}) = -(α₁ θ₁ + α₂ θ₂)` with `θ₁ = arg(iy - s) ∈ [0, π/2)` and
`θ₂ = arg(iy - t) ∈ [π/2, π]`, so that `α₁θ₁ + α₂θ₂ ∈ [α₂π/2, π/2 + α₂π/2] ⊆ [0, π]`, and on
`[0, π]` the sine is bounded below by the smaller of its two endpoint values (`min_sin_le_sin`).
The endpoint identity `sin(α₁π/2 + α₂π) = sin(α₁π/2)`, which uses `α₁ + α₂ = 1`, turns that bound
into `c = min(sin(πα₁/2), sin(πα₂/2)) > 0` (`sinConst`, `sinConst_mul_le_neg_im`).  There is no
cancellation at all:

```
-Im(C_{α₁}[μ₁] · C_{α₂}[μ₂])(iy) ≥ c · (∫ |iy - s|^{-α₁} dμ₁) · (∫ |iy - t|^{-α₂} dμ₂)
```

(`neg_im_integral_mul_ge`, `sinConst_mul_prod_le`).  With the logarithmic densities above each of
the two factors is at least `2^{-α} · 4 (log y)^{-1/4}` (`rpow_tail_le_integral`, from the exact
tail `∫_y^∞ du/(u log^{5/4} u) = 4 (log y)^{-1/4}`), whence

```
-Im(C_{α₁}[μ₁] · C_{α₂}[μ₂])(iy) ≥ 8 c (log y)^{-1/2}
```

and `∫_3^∞ (log y)^{-1/2} dy/y = ∞` (`not_integrableOn_logDiv`).  For every `ν ∈ M⁺_1(ℝ)`, on the
other hand, `-Im C_1[ν](iy)/y = ∫ dν(τ)/(τ² + y²)` and Tonelli together with the elementary bound
`∫_3^∞ dy/(τ² + y²) ≤ 2/(1 + |τ|)` give

```
∫_3^∞ -Im C_1[ν](iy) dy/y ≤ 2 ∫ (1 + |τ|)^{-1} dν < ∞
```

(`integrableOn_neg_im_div`).  The two statements contradict each other, so no `ν ∈ M⁺_1(ℝ)`
represents the product and the pair is not universal (`not_universal_of_sum_eq_one`).

## The real-order polynomial kernel

`EvenLatticePositivity.integral_polynomial_mul_inv_pow_eq_zero` annihilates polynomials of degree
`≤ N - 2` against `(z-τ)^{-N}` for a **natural** `N` only.  The companion proved here,
`integrable_and_integral_polynomial_mul_cpow_eq_zero`, is the same statement at an arbitrary real
order `N > 0`, off the real axis, with the degree condition in the coefficient form used elsewhere
in this development (`∀ k, P.coeff k ≠ 0 → (k : ℝ) + 1 < N - 1`), which is insensitive to the
`natDegree` of the zero polynomial.  The proof is the real-order transcription of the integer
argument: the binomial identity `τ^j = Σ_i C(j,i) z^{j-i} (-(z-τ))^i` turns a monomial into a
combination of pure powers `(z-τ)^{i-N}` — the principal branch adds exponents with no branch
condition because the base is the same (`Complex.cpow_add`) — and for a real exponent `s < -1` the
primitive `(z-τ)^{s+1}/(-(s+1))` vanishes at both ends of the line, so `∫_ℝ (z-τ)^s dτ = 0`
(`integral_cpow_sub_eq_zero`).

## Reuse

`MemM`, `weight`, `cauchyStieltjes`, `kappa`, `norm_cpow_sub_le`, `continuous_cpow_sub`,
`mem_slitPlane_sub`, `sub_ofReal_ne_zero`, `integrable_cpow_sub`, `sigmaFinite_of_memM` come from
`PositivityBelowOne`; `norm_cpow_ofReal` from `BetaKernel`; `hasDerivAt_cauchyStieltjes` from
`FractionalReduction`; `integrable_abs_rpow_mul_weight` and `Universal` from `PowerLawExclusion`.
Nothing is restated.
-/

namespace CauchyStieltjesUniversalPairs.BoundaryLineOne

open Real MeasureTheory Set Filter Topology

open CauchyStieltjesUniversalPairs.BetaKernel

open CauchyStieltjesUniversalPairs.PositivityBelowOne

open CauchyStieltjesUniversalPairs.FractionalReduction

open CauchyStieltjesUniversalPairs.PowerLawExclusion

/-! ## A lower bound for the sine on a subinterval of `[0, π]` -/

/-- On `[0, π]` the sine is bounded below by the smaller of its two endpoint values. -/
lemma min_sin_le_sin {l x u : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hxu : x ≤ u) (hu : u ≤ π) :
    min (Real.sin l) (Real.sin u) ≤ Real.sin x := by
  have hpi := Real.pi_pos
  rcases le_total x (π / 2) with hx | hx
  · exact le_trans (min_le_left _ _)
      (strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hx⟩ hlx)
  · refine le_trans (min_le_right _ _) ?_
    rw [← Real.sin_pi_sub u, ← Real.sin_pi_sub x]
    exact strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)

/-- The positive constant of the phase estimate on the critical line: the smaller of the two sines
of half the orders times `π`. -/
noncomputable def sinConst (α₁ α₂ : ℝ) : ℝ :=
  min (Real.sin (α₁ * (π / 2))) (Real.sin (α₂ * (π / 2)))

lemma sinConst_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hsum : α₁ + α₂ = 1) :
    0 < sinConst α₁ α₂ := by
  have hpi := Real.pi_pos
  refine lt_min (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_) <;> nlinarith

/-! ## The logarithmic tail integral -/

lemma invMulLogRpow_nonneg {p u : ℝ} (hu : 1 < u) : 0 ≤ u⁻¹ * Real.log u ^ (-p) :=
  mul_nonneg (inv_nonneg.2 (by linarith)) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)

lemma hasDerivAt_logTail {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun x : ℝ => -4 * Real.log x ^ (-(1 / 4 : ℝ)))
      (u⁻¹ * Real.log u ^ (-(5 / 4 : ℝ))) u := by
  have hu0 : u ≠ 0 := by linarith
  have hlog : 0 < Real.log u := Real.log_pos hu
  have h1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0
  have h2 : HasDerivAt (fun x : ℝ => x ^ (-(1 / 4 : ℝ)))
      (-(1 / 4 : ℝ) * Real.log u ^ (-(1 / 4 : ℝ) - 1)) (Real.log u) :=
    Real.hasDerivAt_rpow_const (Or.inl hlog.ne')
  have h3 := (h2.comp u h1).const_mul (-4 : ℝ)
  rw [show (-(1 / 4 : ℝ) - 1) = -(5 / 4 : ℝ) from by norm_num,
    show (-4 : ℝ) * (-(1 / 4 : ℝ) * Real.log u ^ (-(5 / 4 : ℝ)) * u⁻¹)
      = u⁻¹ * Real.log u ^ (-(5 / 4 : ℝ)) from by ring] at h3
  simpa [Function.comp_def] using h3

lemma tendsto_logTail :
    Tendsto (fun x : ℝ => -4 * Real.log x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := (1 / 4 : ℝ)) (by norm_num)).comp Real.tendsto_log_atTop
  have h2 := h.const_mul (-4 : ℝ)
  simpa [Function.comp_def] using h2

/-- `u^{-1} (log u)^{-5/4}` is integrable on every half line `(a, ∞)` with `a > 1`. -/
lemma integrableOn_logTail {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun u : ℝ => u⁻¹ * Real.log u ^ (-(5 / 4 : ℝ))) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg (hasDerivAt_logTail ha).continuousAt.continuousWithinAt
    (fun _x hx => hasDerivAt_logTail (lt_trans ha hx))
    (fun _x hx => invMulLogRpow_nonneg (lt_trans ha hx)) tendsto_logTail

/-- The exact logarithmic tail: `∫_a^∞ du / (u log^{5/4} u) = 4 (log a)^{-1/4}`. -/
lemma integral_logTail {a : ℝ} (ha : 1 < a) :
    ∫ u : ℝ in Ioi a, u⁻¹ * Real.log u ^ (-(5 / 4 : ℝ)) = 4 * Real.log a ^ (-(1 / 4 : ℝ)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_logTail ha).continuousAt.continuousWithinAt
    (fun x hx => hasDerivAt_logTail (lt_trans ha hx))
    (fun x hx => invMulLogRpow_nonneg (lt_trans ha hx)) tendsto_logTail]
  ring

lemma hasDerivAt_logDiv {y : ℝ} (hy : 1 < y) :
    HasDerivAt (fun x : ℝ => 2 * Real.log x ^ (1 / 2 : ℝ))
      (y⁻¹ * Real.log y ^ (-(1 / 2 : ℝ))) y := by
  have hy0 : y ≠ 0 := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  have h1 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy0
  have h2 : HasDerivAt (fun x : ℝ => x ^ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) * Real.log y ^ ((1 / 2 : ℝ) - 1)) (Real.log y) :=
    Real.hasDerivAt_rpow_const (Or.inl hlog.ne')
  have h3 := (h2.comp y h1).const_mul (2 : ℝ)
  rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) from by norm_num,
    show (2 : ℝ) * ((1 / 2 : ℝ) * Real.log y ^ (-(1 / 2 : ℝ)) * y⁻¹)
      = y⁻¹ * Real.log y ^ (-(1 / 2 : ℝ)) from by ring] at h3
  simpa [Function.comp_def] using h3

lemma tendsto_logDiv : Tendsto (fun x : ℝ => 2 * Real.log x ^ (1 / 2 : ℝ)) atTop atTop := by
  have h := (tendsto_rpow_atTop (y := (1 / 2 : ℝ)) (by norm_num)).comp Real.tendsto_log_atTop
  have h2 := Filter.Tendsto.const_mul_atTop (r := (2 : ℝ)) (by norm_num) h
  simpa [Function.comp_def] using h2

/-- `y^{-1}(log y)^{-1/2}` is **not** integrable on `(3, ∞)`: its primitive `2(log y)^{1/2}` is
unbounded. -/
lemma not_integrableOn_logDiv :
    ¬ IntegrableOn (fun y : ℝ => y⁻¹ * Real.log y ^ (-(1 / 2 : ℝ))) (Ioi (3 : ℝ)) := by
  intro hint
  set S := ∫ y : ℝ in Ioi (3 : ℝ), y⁻¹ * Real.log y ^ (-(1 / 2 : ℝ)) with hS
  have hbound : ∀ x : ℝ, 3 < x →
      2 * Real.log x ^ (1 / 2 : ℝ) ≤ S + 2 * Real.log 3 ^ (1 / 2 : ℝ) := by
    intro x hx
    have hdv : ∀ t ∈ uIcc (3 : ℝ) x, HasDerivAt (fun x : ℝ => 2 * Real.log x ^ (1 / 2 : ℝ))
        (t⁻¹ * Real.log t ^ (-(1 / 2 : ℝ))) t := by
      intro t ht
      rw [uIcc_of_le hx.le] at ht
      exact hasDerivAt_logDiv (by linarith [ht.1])
    have hII : IntervalIntegrable (fun y : ℝ => y⁻¹ * Real.log y ^ (-(1 / 2 : ℝ))) volume 3 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
      exact hint.mono_set Ioc_subset_Ioi_self
    have hfc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdv hII
    rw [intervalIntegral.integral_of_le hx.le] at hfc
    have hle : ∫ y : ℝ in Ioc (3 : ℝ) x, y⁻¹ * Real.log y ^ (-(1 / 2 : ℝ)) ≤ S := by
      refine setIntegral_mono_set hint ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht3 : (3 : ℝ) < t := ht
        exact invMulLogRpow_nonneg (by linarith)
      · exact Eventually.of_forall fun t ht => Ioc_subset_Ioi_self ht
    linarith
  have h1 : ∀ᶠ x : ℝ in atTop,
      2 * Real.log x ^ (1 / 2 : ℝ) ≤ S + 2 * Real.log 3 ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx using hbound x hx
  have h2 : ∀ᶠ x : ℝ in atTop,
      S + 2 * Real.log 3 ^ (1 / 2 : ℝ) < 2 * Real.log x ^ (1 / 2 : ℝ) :=
    tendsto_logDiv.eventually_gt_atTop _
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  linarith

/-! ## The two logarithmic trial measures -/

/-- The logarithmically corrected homogeneous density of order `β` on the half line `(3, ∞)`. -/
noncomputable def logDensity (β u : ℝ) : ℝ :=
  if 3 < u then u ^ (β - 1) * Real.log u ^ (-(5 / 4 : ℝ)) else 0

lemma logDensity_nonneg (β u : ℝ) : 0 ≤ logDensity β u := by
  unfold logDensity
  split_ifs with h
  · exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  · exact le_rfl

lemma logDensity_of_lt {β u : ℝ} (hu : 3 < u) :
    logDensity β u = u ^ (β - 1) * Real.log u ^ (-(5 / 4 : ℝ)) := by
  simp [logDensity, hu]

lemma logDensity_of_le {β u : ℝ} (hu : u ≤ 3) : logDensity β u = 0 := by
  simp [logDensity, not_lt.2 hu]

lemma measurable_logDensity (β : ℝ) : Measurable (logDensity β) := by
  unfold logDensity
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- The order-`β` density is integrable against the order-`β` weight: this is the membership
`μ ∈ M⁺_β(ℝ)` in disguise. -/
lemma integrable_logDensity_mul_weight {β : ℝ} (hβ0 : 0 < β) :
    Integrable (fun u : ℝ => logDensity β u * weight β u) := by
  have hmeas : Measurable (fun u : ℝ => logDensity β u * weight β u) :=
    (measurable_logDensity β).mul (continuous_weight β).measurable
  have h1 : IntegrableOn (fun u : ℝ => logDensity β u * weight β u) (Iic 3) := by
    refine (integrable_zero ℝ ℝ _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    simp [logDensity_of_le hu]
  have h2 : IntegrableOn (fun u : ℝ => logDensity β u * weight β u) (Ioi 3) := by
    refine (integrableOn_logTail (a := 3) (by norm_num)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu3 : (3 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    have hL : (0 : ℝ) ≤ Real.log u ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    have hA : (0 : ℝ) ≤ u ^ (β - 1) := Real.rpow_nonneg hu0.le _
    have hw : weight β u = (1 + u) ^ (-β) := by rw [weight, abs_of_pos hu0]
    have hle : (1 + u) ^ (-β) ≤ u ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith)
    have hsplit : u ^ (β - 1) * u ^ (-β) = u⁻¹ := by
      rw [← Real.rpow_add hu0, show (β - 1) + -β = (-1 : ℝ) from by ring, Real.rpow_neg_one]
    rw [Real.norm_of_nonneg (mul_nonneg (logDensity_nonneg β u) (weight_nonneg β u)),
      logDensity_of_lt hu3, hw]
    calc u ^ (β - 1) * Real.log u ^ (-(5 / 4 : ℝ)) * (1 + u) ^ (-β)
        ≤ u ^ (β - 1) * Real.log u ^ (-(5 / 4 : ℝ)) * u ^ (-β) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hA hL)
      _ = u⁻¹ * Real.log u ^ (-(5 / 4 : ℝ)) := by rw [mul_right_comm, hsplit]
  have hun := h1.union h2
  rwa [Iic_union_Ioi, integrableOn_univ] at hun

/-- The trial measure on the positive half line. -/
noncomputable def lineMeasure (β : ℝ) : Measure ℝ :=
  volume.withDensity (fun u => ENNReal.ofReal (logDensity β u))

/-- The trial measure on the negative half line, the reflection of `lineMeasure`. -/
noncomputable def negMeasure (β : ℝ) : Measure ℝ :=
  Measure.map (fun u : ℝ => -u) (lineMeasure β)

lemma measurable_logDensity_toNNReal (β : ℝ) :
    Measurable (fun u : ℝ => (logDensity β u).toNNReal) :=
  (measurable_logDensity β).real_toNNReal

lemma integral_lineMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (β : ℝ)
    (g : ℝ → E) : ∫ u, g u ∂(lineMeasure β) = ∫ u : ℝ, logDensity β u • g u := by
  rw [lineMeasure,
    show (fun u : ℝ => ENNReal.ofReal (logDensity β u))
        = (fun u : ℝ => (((logDensity β u).toNNReal : NNReal) : ENNReal)) from rfl,
    integral_withDensity_eq_integral_smul (measurable_logDensity_toNNReal β)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [NNReal.smul_def]
  rw [Real.coe_toNNReal _ (logDensity_nonneg β u)]

lemma integrable_lineMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : ℝ}
    {g : ℝ → E} :
    Integrable g (lineMeasure β) ↔ Integrable (fun u : ℝ => logDensity β u • g u) := by
  rw [lineMeasure,
    show (fun u : ℝ => ENNReal.ofReal (logDensity β u))
        = (fun u : ℝ => (((logDensity β u).toNNReal : NNReal) : ENNReal)) from rfl,
    integrable_withDensity_iff_integrable_smul (measurable_logDensity_toNNReal β)]
  refine integrable_congr (Eventually.of_forall fun u => ?_)
  simp only [NNReal.smul_def]
  rw [Real.coe_toNNReal _ (logDensity_nonneg β u)]

lemma memM_lineMeasure {β : ℝ} (hβ0 : 0 < β) : MemM β (lineMeasure β) := by
  rw [MemM, integrable_lineMeasure_iff]
  simpa [smul_eq_mul] using integrable_logDensity_mul_weight hβ0

lemma memM_negMeasure {β : ℝ} (hβ0 : 0 < β) : MemM β (negMeasure β) := by
  rw [MemM, negMeasure,
    integrable_map_measure (continuous_weight β).aestronglyMeasurable measurable_neg.aemeasurable]
  have he : (weight β ∘ fun u : ℝ => -u) = weight β := by
    funext u
    simp [weight, abs_neg]
  rw [he]
  exact memM_lineMeasure hβ0

/-! ## The two transforms as density integrals -/

lemma add_ofReal_ne_zero {z : ℂ} (hz : z.im ≠ 0) (u : ℝ) : z + (u : ℂ) ≠ 0 := by
  intro h
  apply hz
  have h2 : (z + (u : ℂ)).im = 0 := by rw [h]; simp
  simpa using h2

lemma continuous_cpow_add {z : ℂ} (hz : z.im ≠ 0) (c : ℂ) :
    Continuous (fun u : ℝ => (z + (u : ℂ)) ^ c) := by
  have e : (fun u : ℝ => (z + (u : ℂ)) ^ c)
      = (fun τ : ℝ => (z - (τ : ℂ)) ^ c) ∘ (fun u : ℝ => -u) := by
    funext u
    simp [sub_neg_eq_add]
  rw [e]
  exact (continuous_cpow_sub hz c).comp continuous_neg

lemma norm_cpow_add_le {β : ℝ} (hβ : 0 ≤ β) {z : ℂ} (hz : z.im ≠ 0) (u : ℝ) :
    ‖(z + (u : ℂ)) ^ ((-β : ℝ) : ℂ)‖ ≤ kappa z ^ β * weight β u := by
  have h := norm_cpow_sub_le hβ hz (-u)
  rw [show ((-u : ℝ) : ℂ) = -(u : ℂ) from by push_cast; ring, sub_neg_eq_add,
    show weight β (-u) = weight β u from by simp [weight, abs_neg]] at h
  exact h

/-- The integrand of the transform of the reflected trial measure. -/
noncomputable def integrandNeg (β : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  logDensity β u • (z + (u : ℂ)) ^ ((-β : ℝ) : ℂ)

/-- The integrand of the transform of the trial measure on the positive half line. -/
noncomputable def integrandPos (β : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  logDensity β u • (z - (u : ℂ)) ^ ((-β : ℝ) : ℂ)

lemma norm_integrandNeg (β : ℝ) {z : ℂ} (hz : z.im ≠ 0) (u : ℝ) :
    ‖integrandNeg β z u‖ = logDensity β u * ‖z + (u : ℂ)‖ ^ (-β) := by
  rw [integrandNeg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (logDensity_nonneg β u),
    norm_cpow_ofReal (add_ofReal_ne_zero hz u)]

lemma norm_integrandPos (β : ℝ) {z : ℂ} (hz : z.im ≠ 0) (u : ℝ) :
    ‖integrandPos β z u‖ = logDensity β u * ‖z - (u : ℂ)‖ ^ (-β) := by
  rw [integrandPos, norm_smul, Real.norm_eq_abs, abs_of_nonneg (logDensity_nonneg β u),
    norm_cpow_ofReal (sub_ofReal_ne_zero hz u)]

lemma integrable_integrandNeg {β : ℝ} (hβ0 : 0 < β) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (integrandNeg β z) := by
  refine ((integrable_logDensity_mul_weight hβ0).const_mul (kappa z ^ β)).mono' ?_
    (Eventually.of_forall fun u => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact (measurable_logDensity β).smul
      (continuous_cpow_add hz ((-β : ℝ) : ℂ)).measurable
  · rw [integrandNeg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (logDensity_nonneg β u)]
    calc logDensity β u * ‖(z + (u : ℂ)) ^ ((-β : ℝ) : ℂ)‖
        ≤ logDensity β u * (kappa z ^ β * weight β u) :=
          mul_le_mul_of_nonneg_left (norm_cpow_add_le hβ0.le hz u) (logDensity_nonneg β u)
      _ = kappa z ^ β * (logDensity β u * weight β u) := by ring

lemma integrable_integrandPos {β : ℝ} (hβ0 : 0 < β) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (integrandPos β z) := by
  refine ((integrable_logDensity_mul_weight hβ0).const_mul (kappa z ^ β)).mono' ?_
    (Eventually.of_forall fun u => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact (measurable_logDensity β).smul
      (continuous_cpow_sub hz ((-β : ℝ) : ℂ)).measurable
  · rw [integrandPos, norm_smul, Real.norm_eq_abs, abs_of_nonneg (logDensity_nonneg β u)]
    calc logDensity β u * ‖(z - (u : ℂ)) ^ ((-β : ℝ) : ℂ)‖
        ≤ logDensity β u * (kappa z ^ β * weight β u) :=
          mul_le_mul_of_nonneg_left (norm_cpow_sub_le hβ0.le hz u) (logDensity_nonneg β u)
      _ = kappa z ^ β * (logDensity β u * weight β u) := by ring

lemma cauchyStieltjes_lineMeasure (β : ℝ) (z : ℂ) :
    cauchyStieltjes β (lineMeasure β) z = ∫ u : ℝ, integrandPos β z u :=
  integral_lineMeasure β _

lemma cauchyStieltjes_negMeasure (β : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    cauchyStieltjes β (negMeasure β) z = ∫ u : ℝ, integrandNeg β z u := by
  rw [cauchyStieltjes, negMeasure,
    integral_map measurable_neg.aemeasurable
      (continuous_cpow_sub hz ((-β : ℝ) : ℂ)).aestronglyMeasurable,
    show (fun u : ℝ => (z - ((-u : ℝ) : ℂ)) ^ ((-β : ℝ) : ℂ))
      = (fun u : ℝ => (z + (u : ℂ)) ^ ((-β : ℝ) : ℂ)) from by
      funext u
      rw [show ((-u : ℝ) : ℂ) = -(u : ℂ) from by push_cast; ring, sub_neg_eq_add]]
  exact integral_lineMeasure β _

/-! ## The phase estimate -/

/-- **No cancellation on the critical line.**  For `w₁` in the open first quadrant and `w₂` in the
open second quadrant the product `w₁^{-α₁} w₂^{-α₂}` has argument in `(-π, 0)`, and
`-Im(w₁^{-α₁} w₂^{-α₂}) ≥ c ‖w₁‖^{-α₁} ‖w₂‖^{-α₂}` with
`c = min(sin(πα₁/2), sin(πα₂/2)) > 0`. -/
lemma sinConst_mul_le_neg_im {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hsum : α₁ + α₂ = 1)
    {w₁ w₂ : ℂ} (h1re : 0 < w₁.re) (h1im : 0 < w₁.im) (h2re : w₂.re < 0) (h2im : 0 < w₂.im) :
    sinConst α₁ α₂ * (‖w₁‖ ^ (-α₁) * ‖w₂‖ ^ (-α₂))
      ≤ -(w₁ ^ ((-α₁ : ℝ) : ℂ) * w₂ ^ ((-α₂ : ℝ) : ℂ)).im := by
  have hpi := Real.pi_pos
  have hw2 : w₂ ≠ 0 := by
    intro h
    rw [h] at h2re
    simp at h2re
  have ha1l : 0 ≤ w₁.arg := Complex.arg_nonneg_iff.2 h1im.le
  have ha1u : w₁.arg < π / 2 :=
    lt_of_abs_lt (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1re))
  have ha2nn : 0 ≤ w₂.arg := Complex.arg_nonneg_iff.2 h2im.le
  have ha2l : π / 2 ≤ w₂.arg := by
    have hnot : ¬ |w₂.arg| < π / 2 := by
      intro habs
      rcases Complex.abs_arg_lt_pi_div_two_iff.1 habs with h' | h'
      · linarith
      · exact hw2 h'
    have hge := not_lt.1 hnot
    rwa [abs_of_nonneg ha2nn] at hge
  have ha2u : w₂.arg ≤ π := Complex.arg_le_pi w₂
  have e1 : (w₁ ^ ((-α₁ : ℝ) : ℂ)).re = ‖w₁‖ ^ (-α₁) * Real.cos (α₁ * w₁.arg) := by
    rw [Complex.cpow_ofReal_re, show w₁.arg * -α₁ = -(α₁ * w₁.arg) from by ring, Real.cos_neg]
  have f1 : (w₁ ^ ((-α₁ : ℝ) : ℂ)).im = -(‖w₁‖ ^ (-α₁) * Real.sin (α₁ * w₁.arg)) := by
    rw [Complex.cpow_ofReal_im, show w₁.arg * -α₁ = -(α₁ * w₁.arg) from by ring, Real.sin_neg]
    ring
  have e2 : (w₂ ^ ((-α₂ : ℝ) : ℂ)).re = ‖w₂‖ ^ (-α₂) * Real.cos (α₂ * w₂.arg) := by
    rw [Complex.cpow_ofReal_re, show w₂.arg * -α₂ = -(α₂ * w₂.arg) from by ring, Real.cos_neg]
  have f2 : (w₂ ^ ((-α₂ : ℝ) : ℂ)).im = -(‖w₂‖ ^ (-α₂) * Real.sin (α₂ * w₂.arg)) := by
    rw [Complex.cpow_ofReal_im, show w₂.arg * -α₂ = -(α₂ * w₂.arg) from by ring, Real.sin_neg]
    ring
  have hval : -(w₁ ^ ((-α₁ : ℝ) : ℂ) * w₂ ^ ((-α₂ : ℝ) : ℂ)).im
      = Real.sin (α₁ * w₁.arg + α₂ * w₂.arg) * (‖w₁‖ ^ (-α₁) * ‖w₂‖ ^ (-α₂)) := by
    rw [Complex.mul_im, e1, e2, f1, f2, Real.sin_add]
    ring
  rw [hval]
  have hψl : α₂ * (π / 2) ≤ α₁ * w₁.arg + α₂ * w₂.arg := by
    nlinarith [mul_nonneg hα₁.le ha1l, mul_le_mul_of_nonneg_left ha2l hα₂.le]
  have hψu : α₁ * w₁.arg + α₂ * w₂.arg ≤ α₁ * (π / 2) + α₂ * π := by
    nlinarith [mul_le_mul_of_nonneg_left ha1u.le hα₁.le, mul_le_mul_of_nonneg_left ha2u hα₂.le]
  have hupper : Real.sin (α₁ * (π / 2) + α₂ * π) = Real.sin (α₁ * (π / 2)) := by
    rw [show α₁ * (π / 2) + α₂ * π = π - α₁ * (π / 2) from by
      rw [show α₂ = 1 - α₁ from by linarith]; ring, Real.sin_pi_sub]
  have hmin := min_sin_le_sin (l := α₂ * (π / 2)) (u := α₁ * (π / 2) + α₂ * π)
    (by positivity) hψl hψu (by nlinarith)
  rw [hupper] at hmin
  have hcle : sinConst α₁ α₂ ≤ Real.sin (α₁ * w₁.arg + α₂ * w₂.arg) := by
    rw [sinConst, min_comm]
    exact hmin
  have hX : (0 : ℝ) ≤ ‖w₁‖ ^ (-α₁) * ‖w₂‖ ^ (-α₂) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  exact mul_le_mul_of_nonneg_right hcle hX

/-! ## From the pointwise phase estimate to the product of the transforms -/

/-- If the imaginary part of every single term of the double integral is bounded below by `c`
times the product of the moduli, so is the imaginary part of the product of the two integrals.
No Fubini theorem is needed: the double integral is iterated. -/
lemma neg_im_integral_mul_ge {f₁ f₂ : ℝ → ℂ} (hi₁ : Integrable f₁) (hi₂ : Integrable f₂) {c : ℝ}
    (hpt : ∀ u t : ℝ, c * (‖f₁ u‖ * ‖f₂ t‖) ≤ -(f₁ u * f₂ t).im) :
    c * ((∫ u : ℝ, ‖f₁ u‖) * (∫ t : ℝ, ‖f₂ t‖))
      ≤ -((∫ u : ℝ, f₁ u) * (∫ t : ℝ, f₂ t)).im := by
  have hinner : ∀ u : ℝ, c * (‖f₁ u‖ * ∫ t : ℝ, ‖f₂ t‖) ≤ -(f₁ u * (∫ t : ℝ, f₂ t)).im := by
    intro u
    have hmul : Integrable (fun t : ℝ => f₁ u * f₂ t) := hi₂.const_mul _
    have hstep : ∫ t : ℝ, c * (‖f₁ u‖ * ‖f₂ t‖) ≤ ∫ t : ℝ, -(f₁ u * f₂ t).im :=
      integral_mono ((hi₂.norm.const_mul _).const_mul _) hmul.im.neg (fun t => hpt u t)
    rw [integral_const_mul, integral_const_mul] at hstep
    have hend : ∫ t : ℝ, -(f₁ u * f₂ t).im = -(f₁ u * (∫ t : ℝ, f₂ t)).im := by
      rw [integral_neg]
      congr 1
      rw [← integral_const_mul]
      simpa using integral_im hmul
    rwa [hend] at hstep
  have hmulC : Integrable (fun u : ℝ => f₁ u * (∫ t : ℝ, f₂ t)) := hi₁.mul_const _
  have hstep : ∫ u : ℝ, c * (‖f₁ u‖ * ∫ t : ℝ, ‖f₂ t‖)
      ≤ ∫ u : ℝ, -(f₁ u * (∫ t : ℝ, f₂ t)).im :=
    integral_mono ((hi₁.norm.mul_const _).const_mul _) hmulC.im.neg hinner
  rw [integral_const_mul, integral_mul_const] at hstep
  have hend : ∫ u : ℝ, -(f₁ u * (∫ t : ℝ, f₂ t)).im
      = -((∫ u : ℝ, f₁ u) * (∫ t : ℝ, f₂ t)).im := by
    rw [integral_neg]
    congr 1
    rw [← integral_mul_const]
    simpa using integral_im hmulC
  rwa [hend] at hstep

/-! ## The point `iy` of the imaginary axis -/

/-- The point `iy` of the positive imaginary axis. -/
noncomputable def imPoint (y : ℝ) : ℂ := (y : ℂ) * Complex.I

@[simp] lemma imPoint_re (y : ℝ) : (imPoint y).re = 0 := by simp [imPoint]

@[simp] lemma imPoint_im (y : ℝ) : (imPoint y).im = y := by simp [imPoint]

@[simp] lemma norm_imPoint (y : ℝ) : ‖imPoint y‖ = |y| := by
  rw [imPoint, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma imPoint_im_ne_zero {y : ℝ} (hy : 0 < y) : (imPoint y).im ≠ 0 := by
  rw [imPoint_im]
  exact hy.ne'

lemma norm_imPoint_add_le {y u : ℝ} (hy : 0 < y) (hyu : y < u) :
    ‖imPoint y + (u : ℂ)‖ ≤ 2 * u := by
  have h := norm_add_le (imPoint y) ((u : ℂ))
  rw [norm_imPoint, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
    abs_of_pos (show (0 : ℝ) < u by linarith)] at h
  linarith

lemma norm_imPoint_sub_le {y u : ℝ} (hy : 0 < y) (hyu : y < u) :
    ‖imPoint y - (u : ℂ)‖ ≤ 2 * u := by
  have h := norm_sub_le (imPoint y) ((u : ℂ))
  rw [norm_imPoint, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
    abs_of_pos (show (0 : ℝ) < u by linarith)] at h
  linarith

lemma norm_imPoint_add_pos {y u : ℝ} (hu : 0 < u) : 0 < ‖imPoint y + (u : ℂ)‖ := by
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm (imPoint y + (u : ℂ)))
  simp only [Complex.add_re, imPoint_re, Complex.ofReal_re, zero_add]
  rwa [abs_of_pos hu]

lemma norm_imPoint_sub_pos {y u : ℝ} (hu : 0 < u) : 0 < ‖imPoint y - (u : ℂ)‖ := by
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm (imPoint y - (u : ℂ)))
  simp only [Complex.sub_re, imPoint_re, Complex.ofReal_re, zero_sub]
  rw [abs_neg]
  rwa [abs_of_pos hu]

/-- **The phase estimate, integrated.**  On the positive imaginary axis minus the imaginary part of
the product of the two transforms dominates `c` times the product of the two integrals of the
modulus of the kernel. -/
lemma sinConst_mul_prod_le {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hsum : α₁ + α₂ = 1)
    {y : ℝ} (hy : 0 < y) :
    sinConst α₁ α₂ * ((∫ u : ℝ, ‖integrandNeg α₁ (imPoint y) u‖) *
        (∫ t : ℝ, ‖integrandPos α₂ (imPoint y) t‖))
      ≤ -((∫ u : ℝ, integrandNeg α₁ (imPoint y) u) *
          (∫ t : ℝ, integrandPos α₂ (imPoint y) t)).im := by
  have hz : (imPoint y).im ≠ 0 := imPoint_im_ne_zero hy
  refine neg_im_integral_mul_ge (integrable_integrandNeg hα₁ hz)
    (integrable_integrandPos hα₂ hz) (fun u t => ?_)
  by_cases hu : 3 < u
  · by_cases ht : 3 < t
    · have hw1re : 0 < (imPoint y + (u : ℂ)).re := by
        simp only [Complex.add_re, imPoint_re, Complex.ofReal_re, zero_add]
        linarith
      have hw1im : 0 < (imPoint y + (u : ℂ)).im := by simpa using hy
      have hw2re : (imPoint y - (t : ℂ)).re < 0 := by
        simp only [Complex.sub_re, imPoint_re, Complex.ofReal_re, zero_sub, neg_lt_zero]
        linarith
      have hw2im : 0 < (imPoint y - (t : ℂ)).im := by simpa using hy
      have hbase := sinConst_mul_le_neg_im hα₁ hα₂ hsum hw1re hw1im hw2re hw2im
      have hd1 : (0 : ℝ) ≤ logDensity α₁ u := logDensity_nonneg _ _
      have hd2 : (0 : ℝ) ≤ logDensity α₂ t := logDensity_nonneg _ _
      have hprod : integrandNeg α₁ (imPoint y) u * integrandPos α₂ (imPoint y) t
          = ((logDensity α₁ u * logDensity α₂ t : ℝ) : ℂ) *
            ((imPoint y + (u : ℂ)) ^ ((-α₁ : ℝ) : ℂ) *
              (imPoint y - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ)) := by
        rw [integrandNeg, integrandPos, Complex.real_smul, Complex.real_smul]
        push_cast
        ring
      have him : (integrandNeg α₁ (imPoint y) u * integrandPos α₂ (imPoint y) t).im
          = (logDensity α₁ u * logDensity α₂ t) *
            ((imPoint y + (u : ℂ)) ^ ((-α₁ : ℝ) : ℂ) *
              (imPoint y - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ)).im := by
        rw [hprod]
        simp [Complex.mul_im]
      rw [him, norm_integrandNeg α₁ hz u, norm_integrandPos α₂ hz t]
      have hstep := mul_le_mul_of_nonneg_left hbase (mul_nonneg hd1 hd2)
      calc sinConst α₁ α₂ * (logDensity α₁ u * ‖imPoint y + (u : ℂ)‖ ^ (-α₁) *
            (logDensity α₂ t * ‖imPoint y - (t : ℂ)‖ ^ (-α₂)))
          = (logDensity α₁ u * logDensity α₂ t) * (sinConst α₁ α₂ *
              (‖imPoint y + (u : ℂ)‖ ^ (-α₁) * ‖imPoint y - (t : ℂ)‖ ^ (-α₂))) := by ring
        _ ≤ (logDensity α₁ u * logDensity α₂ t) *
              -((imPoint y + (u : ℂ)) ^ ((-α₁ : ℝ) : ℂ) *
                (imPoint y - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ)).im := hstep
        _ = -((logDensity α₁ u * logDensity α₂ t) *
              ((imPoint y + (u : ℂ)) ^ ((-α₁ : ℝ) : ℂ) *
                (imPoint y - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ)).im) := by ring
    · have h0 : integrandPos α₂ (imPoint y) t = 0 := by
        rw [integrandPos, logDensity_of_le (not_lt.1 ht), zero_smul]
      rw [h0]
      simp
  · have h0 : integrandNeg α₁ (imPoint y) u = 0 := by
      rw [integrandNeg, logDensity_of_le (not_lt.1 hu), zero_smul]
    rw [h0]
    simp

/-! ## The lower bound on each factor -/

/-- The modulus integral of the logarithmic datum against a kernel of size at most `2u` on the far
half line is at least `2^{-β} · 4 (log y)^{-1/4}`. -/
lemma rpow_tail_le_integral {β : ℝ} (hβ0 : 0 ≤ β) {y : ℝ} (hy : 3 ≤ y) {r : ℝ → ℝ}
    (hrnn : ∀ u : ℝ, 0 ≤ r u) (hrpos : ∀ u : ℝ, y < u → 0 < r u)
    (hr : ∀ u : ℝ, y < u → r u ≤ 2 * u)
    (hint : Integrable (fun u : ℝ => logDensity β u * r u ^ (-β))) :
    2 ^ (-β) * (4 * Real.log y ^ (-(1 / 4 : ℝ))) ≤ ∫ u : ℝ, logDensity β u * r u ^ (-β) := by
  have hy1 : (1 : ℝ) < y := by linarith
  have hnn : ∀ u : ℝ, 0 ≤ logDensity β u * r u ^ (-β) :=
    fun u => mul_nonneg (logDensity_nonneg β u) (Real.rpow_nonneg (hrnn u) _)
  have h1 : ∫ u : ℝ in Ioi y, logDensity β u * r u ^ (-β)
      ≤ ∫ u : ℝ, logDensity β u * r u ^ (-β) :=
    setIntegral_le_integral hint (Eventually.of_forall hnn)
  have h2 : ∫ u : ℝ in Ioi y, 2 ^ (-β) * (u⁻¹ * Real.log u ^ (-(5 / 4 : ℝ)))
      ≤ ∫ u : ℝ in Ioi y, logDensity β u * r u ^ (-β) := by
    refine setIntegral_mono_on ((integrableOn_logTail hy1).const_mul _) hint.integrableOn
      measurableSet_Ioi (fun u hu => ?_)
    have huy : y < u := hu
    have hu3 : (3 : ℝ) < u := lt_of_le_of_lt hy huy
    have hu0 : (0 : ℝ) < u := by linarith
    have hL : (0 : ℝ) ≤ Real.log u ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    have hmul : (2 * u) ^ (-β) = 2 ^ (-β) * u ^ (-β) := Real.mul_rpow (by norm_num) hu0.le
    have hstep : 2 ^ (-β) * u ^ (-β) ≤ r u ^ (-β) := by
      rw [← hmul]
      exact Real.rpow_le_rpow_of_nonpos (hrpos u huy) (hr u huy) (by linarith)
    have hsplit : u ^ (β - 1) * u ^ (-β) = u⁻¹ := by
      rw [← Real.rpow_add hu0, show (β - 1) + -β = (-1 : ℝ) from by ring, Real.rpow_neg_one]
    calc 2 ^ (-β) * (u⁻¹ * Real.log u ^ (-(5 / 4 : ℝ)))
        = (u ^ (β - 1) * Real.log u ^ (-(5 / 4 : ℝ))) * (2 ^ (-β) * u ^ (-β)) := by
          rw [← hsplit]; ring
      _ ≤ (u ^ (β - 1) * Real.log u ^ (-(5 / 4 : ℝ))) * r u ^ (-β) :=
          mul_le_mul_of_nonneg_left hstep (mul_nonneg (Real.rpow_nonneg hu0.le _) hL)
      _ = logDensity β u * r u ^ (-β) := by rw [logDensity_of_lt hu3]
  rw [integral_const_mul, integral_logTail hy1] at h2
  linarith

/-! ## The order one functional of an admissible measure -/

lemma integrable_inv_sq_add {ν : Measure ℝ} (hν : MemM 1 ν) {y : ℝ} (hy : 1 ≤ y) :
    Integrable (fun τ : ℝ => (τ ^ 2 + y ^ 2)⁻¹) ν := by
  have hne : ∀ τ : ℝ, τ ^ 2 + y ^ 2 ≠ 0 := by
    intro τ
    nlinarith [sq_nonneg τ]
  have hcont : Continuous fun τ : ℝ => (τ ^ 2 + y ^ 2)⁻¹ :=
    ((continuous_pow 2).add continuous_const).inv₀ hne
  refine (hν.const_mul 2).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  have hpos : (0 : ℝ) < τ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg τ]
  have hkey : (1 + |τ|) / 2 ≤ τ ^ 2 + y ^ 2 := by
    rcases le_total |τ| 1 with h | h
    · nlinarith [sq_nonneg τ, abs_nonneg τ, sq_nonneg (y - 1)]
    · nlinarith [sq_abs τ, abs_nonneg τ, sq_nonneg y]
  have hinv : (τ ^ 2 + y ^ 2)⁻¹ ≤ ((1 + |τ|) / 2)⁻¹ := inv_anti₀ (by positivity) hkey
  have heq : ((1 + |τ|) / 2)⁻¹ = 2 * weight 1 τ := by
    rw [weight, Real.rpow_neg_one, inv_div]
    ring
  rw [Real.norm_of_nonneg (by positivity), ← heq]
  exact hinv

/-- The order one functional on the imaginary axis is the Poisson-type integral. -/
lemma neg_im_cauchyStieltjes_one {ν : Measure ℝ} (hν : MemM 1 ν) {y : ℝ} (hy : 0 < y) :
    -(cauchyStieltjes 1 ν (imPoint y)).im / y = ∫ τ : ℝ, (τ ^ 2 + y ^ 2)⁻¹ ∂ν := by
  have hz : (imPoint y).im ≠ 0 := imPoint_im_ne_zero hy
  have hint : Integrable (fun τ : ℝ => (imPoint y - (τ : ℂ)) ^ ((-1 : ℝ) : ℂ)) ν :=
    integrable_cpow_sub zero_le_one hν hz
  have hform : ∀ τ : ℝ,
      -((imPoint y - (τ : ℂ)) ^ ((-1 : ℝ) : ℂ)).im / y = (τ ^ 2 + y ^ 2)⁻¹ := by
    intro τ
    have h1 : (imPoint y - (τ : ℂ)) ^ ((-1 : ℝ) : ℂ) = (imPoint y - (τ : ℂ))⁻¹ := by
      rw [show ((-1 : ℝ) : ℂ) = (-1 : ℂ) from by push_cast; ring, Complex.cpow_neg_one]
    have h2 : (imPoint y - (τ : ℂ)).im = y := by simp
    have h3 : Complex.normSq (imPoint y - (τ : ℂ)) = τ ^ 2 + y ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, imPoint_re, imPoint_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_sub, sub_zero]
      ring
    have hpos : (0 : ℝ) < τ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg τ]
    rw [h1, Complex.inv_im, h2, h3]
    field_simp
  have hswap : (∫ τ : ℝ, (imPoint y - (τ : ℂ)) ^ ((-1 : ℝ) : ℂ) ∂ν).im
      = ∫ τ : ℝ, ((imPoint y - (τ : ℂ)) ^ ((-1 : ℝ) : ℂ)).im ∂ν := by
    simpa using (integral_im hint).symm
  rw [cauchyStieltjes, hswap, ← integral_neg, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall hform)

lemma inner_lintegral_le (τ : ℝ) :
    ∫⁻ y : ℝ in Ioi (3 : ℝ), ENNReal.ofReal ((τ ^ 2 + y ^ 2)⁻¹)
      ≤ ENNReal.ofReal (2 * weight 1 τ) := by
  have hcw : ContinuousWithinAt (fun y : ℝ => -(2 * (|τ| + y)⁻¹)) (Ici (3 : ℝ)) 3 := by
    have hne : |τ| + (3 : ℝ) ≠ 0 := by positivity
    exact ((((continuous_const.add continuous_id).continuousAt).inv₀ hne).const_mul
      (2 : ℝ)).neg.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (3 : ℝ),
      HasDerivAt (fun y : ℝ => -(2 * (|τ| + y)⁻¹)) (2 * ((|τ| + x) ^ 2)⁻¹) x := by
    intro x hx
    have hx3 : (3 : ℝ) < x := hx
    have hne : |τ| + x ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => |τ| + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add |τ|
    have h3 := ((h1.inv hne).const_mul (2 : ℝ)).neg
    convert h3 using 1
    field_simp
  have hnonneg : ∀ x ∈ Ioi (3 : ℝ), (0 : ℝ) ≤ 2 * ((|τ| + x) ^ 2)⁻¹ := by
    intro x hx
    have hx3 : (3 : ℝ) < x := hx
    positivity
  have htend : Tendsto (fun y : ℝ => -(2 * (|τ| + y)⁻¹)) atTop (𝓝 0) := by
    have h := (tendsto_atTop_add_const_left atTop |τ| tendsto_id).inv_tendsto_atTop
    have h2 := (h.const_mul (2 : ℝ)).neg
    simpa using h2
  have hintOn : IntegrableOn (fun x : ℝ => 2 * ((|τ| + x) ^ 2)⁻¹) (Ioi (3 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg hcw hderiv hnonneg htend
  have hvalue : ∫ x : ℝ in Ioi (3 : ℝ), 2 * ((|τ| + x) ^ 2)⁻¹ = 2 * (|τ| + 3)⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcw hderiv hnonneg htend]
    ring
  calc ∫⁻ y : ℝ in Ioi (3 : ℝ), ENNReal.ofReal ((τ ^ 2 + y ^ 2)⁻¹)
      ≤ ∫⁻ y : ℝ in Ioi (3 : ℝ), ENNReal.ofReal (2 * ((|τ| + y) ^ 2)⁻¹) := by
        refine setLIntegral_mono (by fun_prop) (fun y hy => ?_)
        have hy3 : (3 : ℝ) < y := hy
        refine ENNReal.ofReal_le_ofReal ?_
        have hkey : (|τ| + y) ^ 2 ≤ 2 * (τ ^ 2 + y ^ 2) := by
          nlinarith [sq_nonneg (|τ| - y), sq_abs τ]
        have hpos2 : (0 : ℝ) < (|τ| + y) ^ 2 := by positivity
        have hpos : (0 : ℝ) < τ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg τ]
        have hstep : ((2 : ℝ) * (τ ^ 2 + y ^ 2))⁻¹ ≤ ((|τ| + y) ^ 2)⁻¹ :=
          inv_anti₀ hpos2 hkey
        calc (τ ^ 2 + y ^ 2)⁻¹ = 2 * ((2 : ℝ) * (τ ^ 2 + y ^ 2))⁻¹ := by
              rw [mul_inv]
              field_simp
          _ ≤ 2 * ((|τ| + y) ^ 2)⁻¹ := by linarith
    _ = ENNReal.ofReal (∫ y : ℝ in Ioi (3 : ℝ), 2 * ((|τ| + y) ^ 2)⁻¹) :=
        (ofReal_integral_eq_lintegral_ofReal hintOn
          ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun y hy => hnonneg y hy))).symm
    _ ≤ ENNReal.ofReal (2 * weight 1 τ) := by
        rw [hvalue]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [weight, Real.rpow_neg_one]
        have h1 : (0 : ℝ) < |τ| + 3 := by positivity
        have h2 : (0 : ℝ) < 1 + |τ| := by positivity
        have h3 : (|τ| + 3)⁻¹ ≤ (1 + |τ|)⁻¹ := inv_anti₀ h2 (by linarith)
        linarith

/-- Tonelli, with the elementary bound `∫_3^∞ dy/(τ² + y²) ≤ 2/(1 + |τ|)`. -/
lemma lintegral_inv_sq_add_lt_top {ν : Measure ℝ} [SigmaFinite ν] (hν : MemM 1 ν) :
    ∫⁻ y : ℝ in Ioi (3 : ℝ), (∫⁻ τ : ℝ, ENNReal.ofReal ((τ ^ 2 + y ^ 2)⁻¹) ∂ν) < ⊤ := by
  have hswap : AEMeasurable
      (Function.uncurry fun (y : ℝ) (τ : ℝ) => ENNReal.ofReal ((τ ^ 2 + y ^ 2)⁻¹))
      ((volume.restrict (Ioi (3 : ℝ))).prod ν) := by
    refine Measurable.aemeasurable ?_
    unfold Function.uncurry
    fun_prop
  calc ∫⁻ y : ℝ in Ioi (3 : ℝ), (∫⁻ τ : ℝ, ENNReal.ofReal ((τ ^ 2 + y ^ 2)⁻¹) ∂ν)
      = ∫⁻ τ : ℝ, (∫⁻ y : ℝ in Ioi (3 : ℝ), ENNReal.ofReal ((τ ^ 2 + y ^ 2)⁻¹)) ∂ν :=
        lintegral_lintegral_swap hswap
    _ ≤ ∫⁻ τ : ℝ, ENNReal.ofReal (2 * weight 1 τ) ∂ν :=
        lintegral_mono fun τ => inner_lintegral_le τ
    _ = ENNReal.ofReal (∫ τ : ℝ, 2 * weight 1 τ ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal (hν.const_mul 2)
          (Eventually.of_forall fun τ =>
            mul_nonneg (by norm_num) (weight_nonneg 1 τ))).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma continuousOn_neg_im_div {ν : Measure ℝ} (hν : MemM 1 ν) :
    ContinuousOn (fun y : ℝ => -(cauchyStieltjes 1 ν (imPoint y)).im / y) (Ioi (3 : ℝ)) := by
  intro y hy
  have hy3 : (3 : ℝ) < y := hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hzim : (imPoint y).im ≠ 0 := imPoint_im_ne_zero hy0
  have hcs : ContinuousAt (cauchyStieltjes 1 ν) (imPoint y) :=
    (hasDerivAt_cauchyStieltjes zero_le_one hν hzim).continuousAt
  have hp : ContinuousAt imPoint y := by
    unfold imPoint
    fun_prop
  have h1 : ContinuousAt (fun y : ℝ => cauchyStieltjes 1 ν (imPoint y)) y := hcs.comp hp
  have h2 : ContinuousAt (fun y : ℝ => -(cauchyStieltjes 1 ν (imPoint y)).im / y) y :=
    ((Complex.continuous_im.continuousAt.comp h1).neg).div continuousAt_id hy0.ne'
  exact h2.continuousWithinAt

/-- **Finiteness of the order one functional.**  For `ν ∈ M⁺_1(ℝ)` the function
`y ↦ -Im C_1[ν](iy)/y` is integrable on `(3, ∞)`, because `∫_3^∞ dy/(τ² + y²) ≤ 2/(1 + |τ|)`. -/
lemma integrableOn_neg_im_div {ν : Measure ℝ} (hν : MemM 1 ν) :
    IntegrableOn (fun y : ℝ => -(cauchyStieltjes 1 ν (imPoint y)).im / y) (Ioi (3 : ℝ)) := by
  have hsf : SigmaFinite ν := sigmaFinite_of_memM zero_le_one hν
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (3 : ℝ))]
      fun y : ℝ => -(cauchyStieltjes 1 ν (imPoint y)).im / y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy3 : (3 : ℝ) < y := hy
    rw [neg_im_cauchyStieltjes_one hν (by linarith)]
    exact integral_nonneg fun τ => by positivity
  have hkey : ∀ y : ℝ, y ∈ Ioi (3 : ℝ) →
      ENNReal.ofReal (-(cauchyStieltjes 1 ν (imPoint y)).im / y)
        = ∫⁻ τ : ℝ, ENNReal.ofReal ((τ ^ 2 + y ^ 2)⁻¹) ∂ν := by
    intro y hy
    have hy3 : (3 : ℝ) < y := hy
    rw [neg_im_cauchyStieltjes_one hν (by linarith)]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_inv_sq_add hν (by linarith))
      (Eventually.of_forall fun τ => by positivity)
  refine ⟨(continuousOn_neg_im_div hν).aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn,
    setLIntegral_congr_fun measurableSet_Ioi (fun y hy => hkey y hy)]
  exact lintegral_inv_sq_add_lt_top hν

/-! ## The exclusion of the critical line -/

/-- **No pair of positive orders summing to one is universal.** -/
theorem not_universal_of_sum_eq_one {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hsum : α₁ + α₂ = 1) :
    ¬ Universal α₁ α₂ := by
  intro hU
  obtain ⟨ν, hν, heq⟩ :=
    hU (negMeasure α₁) (lineMeasure α₂) (memM_negMeasure h₁) (memM_lineMeasure h₂)
  rw [hsum] at hν heq
  have hcpos : 0 < sinConst α₁ α₂ := sinConst_pos h₁ h₂ hsum
  have hlow : ∀ y : ℝ, y ∈ Ioi (3 : ℝ) →
      8 * sinConst α₁ α₂ * (y⁻¹ * Real.log y ^ (-(1 / 2 : ℝ)))
        ≤ -(cauchyStieltjes 1 ν (imPoint y)).im / y := by
    intro y hy
    have hy3 : (3 : ℝ) < y := hy
    have hy0 : (0 : ℝ) < y := by linarith
    have hz : (imPoint y).im ≠ 0 := imPoint_im_ne_zero hy0
    have hlogpos : 0 < Real.log y := Real.log_pos (by linarith)
    have hf₁ : 2 ^ (-α₁) * (4 * Real.log y ^ (-(1 / 4 : ℝ)))
        ≤ ∫ u : ℝ, ‖integrandNeg α₁ (imPoint y) u‖ := by
      have hcongr : (fun u : ℝ => ‖integrandNeg α₁ (imPoint y) u‖)
          = fun u : ℝ => logDensity α₁ u * ‖imPoint y + (u : ℂ)‖ ^ (-α₁) := by
        funext u
        exact norm_integrandNeg α₁ hz u
      rw [hcongr]
      refine rpow_tail_le_integral h₁.le hy3.le (fun u => norm_nonneg _)
        (fun u hu => norm_imPoint_add_pos (by linarith))
        (fun u hu => norm_imPoint_add_le hy0 hu) ?_
      rw [← hcongr]
      exact (integrable_integrandNeg h₁ hz).norm
    have hf₂ : 2 ^ (-α₂) * (4 * Real.log y ^ (-(1 / 4 : ℝ)))
        ≤ ∫ t : ℝ, ‖integrandPos α₂ (imPoint y) t‖ := by
      have hcongr : (fun t : ℝ => ‖integrandPos α₂ (imPoint y) t‖)
          = fun t : ℝ => logDensity α₂ t * ‖imPoint y - (t : ℂ)‖ ^ (-α₂) := by
        funext t
        exact norm_integrandPos α₂ hz t
      rw [hcongr]
      refine rpow_tail_le_integral h₂.le hy3.le (fun u => norm_nonneg _)
        (fun u hu => norm_imPoint_sub_pos (by linarith))
        (fun u hu => norm_imPoint_sub_le hy0 hu) ?_
      rw [← hcongr]
      exact (integrable_integrandPos h₂ hz).norm
    have hA₁ : (0 : ℝ) ≤ 2 ^ (-α₁) * (4 * Real.log y ^ (-(1 / 4 : ℝ))) := by positivity
    have hA₂ : (0 : ℝ) ≤ 2 ^ (-α₂) * (4 * Real.log y ^ (-(1 / 4 : ℝ))) := by positivity
    have hprod : (2 ^ (-α₁) * (4 * Real.log y ^ (-(1 / 4 : ℝ)))) *
        (2 ^ (-α₂) * (4 * Real.log y ^ (-(1 / 4 : ℝ))))
        = 8 * Real.log y ^ (-(1 / 2 : ℝ)) := by
      have e1 : (2 : ℝ) ^ (-α₁) * 2 ^ (-α₂) = 2⁻¹ := by
        rw [← Real.rpow_add (by norm_num), show -α₁ + -α₂ = (-1 : ℝ) from by linarith,
          Real.rpow_neg_one]
      have e2 : Real.log y ^ (-(1 / 4 : ℝ)) * Real.log y ^ (-(1 / 4 : ℝ))
          = Real.log y ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hlogpos]
        norm_num
      calc (2 ^ (-α₁) * (4 * Real.log y ^ (-(1 / 4 : ℝ)))) *
            (2 ^ (-α₂) * (4 * Real.log y ^ (-(1 / 4 : ℝ))))
          = (2 ^ (-α₁) * 2 ^ (-α₂)) * (16 *
              (Real.log y ^ (-(1 / 4 : ℝ)) * Real.log y ^ (-(1 / 4 : ℝ)))) := by ring
        _ = 2⁻¹ * (16 * Real.log y ^ (-(1 / 2 : ℝ))) := by rw [e1, e2]
        _ = 8 * Real.log y ^ (-(1 / 2 : ℝ)) := by ring
    have hmain := sinConst_mul_prod_le h₁ h₂ hsum hy0
    rw [← cauchyStieltjes_negMeasure α₁ hz, ← cauchyStieltjes_lineMeasure α₂ (imPoint y),
      heq (imPoint y) hz] at hmain
    have hstep : sinConst α₁ α₂ * (8 * Real.log y ^ (-(1 / 2 : ℝ)))
        ≤ -(cauchyStieltjes 1 ν (imPoint y)).im := by
      refine le_trans ?_ hmain
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hf₁ hf₂ hA₂ (le_trans hA₁ hf₁)) hcpos.le
    rw [le_div_iff₀ hy0]
    calc 8 * sinConst α₁ α₂ * (y⁻¹ * Real.log y ^ (-(1 / 2 : ℝ))) * y
        = sinConst α₁ α₂ * (8 * Real.log y ^ (-(1 / 2 : ℝ))) * (y⁻¹ * y) := by ring
      _ = sinConst α₁ α₂ * (8 * Real.log y ^ (-(1 / 2 : ℝ))) := by
          rw [inv_mul_cancel₀ hy0.ne', mul_one]
      _ ≤ -(cauchyStieltjes 1 ν (imPoint y)).im := hstep
  refine not_integrableOn_logDiv ?_
  have hcne : (8 * sinConst α₁ α₂) ≠ 0 := by positivity
  have hbig : IntegrableOn (fun y : ℝ => 8 * sinConst α₁ α₂ * (y⁻¹ * Real.log y ^ (-(1 / 2 : ℝ))))
      (Ioi (3 : ℝ)) := by
    refine Integrable.mono' (integrableOn_neg_im_div hν) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy3 : (3 : ℝ) < y := hy
      have hnn : (0 : ℝ) ≤ 8 * sinConst α₁ α₂ * (y⁻¹ * Real.log y ^ (-(1 / 2 : ℝ))) :=
        mul_nonneg (by positivity) (invMulLogRpow_nonneg (by linarith))
      rw [Real.norm_of_nonneg hnn]
      exact hlow y hy
  have hsmall := hbig.const_mul (8 * sinConst α₁ α₂)⁻¹
  refine hsmall.congr (Eventually.of_forall fun y => ?_)
  field_simp

/-! ## The real-order polynomial kernel -/

lemma hasDerivAt_cpow_sub_real {c z : ℂ} (hz : z.im ≠ 0) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => (z - (r : ℂ)) ^ c) (-(c * (z - (τ : ℂ)) ^ (c - 1))) τ := by
  have h1 : HasDerivAt (fun w : ℂ => z - w) (-1) ((τ : ℝ) : ℂ) := by
    simpa using (hasDerivAt_id ((τ : ℝ) : ℂ)).const_sub z
  have h3 := (h1.cpow_const (c := c) (mem_slitPlane_sub hz τ)).comp_ofReal
  convert h3 using 1
  ring

lemma tendsto_norm_sub_ofReal_atTop (z : ℂ) :
    Tendsto (fun τ : ℝ => ‖z - (τ : ℂ)‖) atTop atTop := by
  refine tendsto_atTop_mono (fun τ => ?_) (tendsto_atTop_add_const_left _ (-z.re) tendsto_id)
  have h := Complex.abs_re_le_norm (z - (τ : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  have h2 := neg_le_abs (z.re - τ)
  simp only [id_eq]
  linarith

lemma tendsto_norm_sub_ofReal_atBot (z : ℂ) :
    Tendsto (fun τ : ℝ => ‖z - (τ : ℂ)‖) atBot atTop := by
  refine tendsto_atTop_mono (fun τ => ?_)
    (tendsto_atTop_add_const_left _ z.re tendsto_neg_atBot_atTop)
  have h := Complex.abs_re_le_norm (z - (τ : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  have h2 := le_abs_self (z.re - τ)
  linarith

/-- **Pure powers of real exponent `< -1` are annihilated.**  For `s < -1` and `Im z ≠ 0` the
integral `∫_ℝ (z - τ)^s dτ` converges absolutely and vanishes. -/
lemma integral_cpow_sub_eq_zero {s : ℝ} (hs : s < -1) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun τ : ℝ => (z - (τ : ℂ)) ^ ((s : ℝ) : ℂ)) ∧
      ∫ τ : ℝ, (z - (τ : ℂ)) ^ ((s : ℝ) : ℂ) = 0 := by
  have hNpos : (0 : ℝ) < -s := by linarith
  have hweight : Integrable (weight (-s)) := by
    have h := integrable_abs_rpow_mul_weight (κ := 1) (N := -s) one_pos (by linarith)
    refine h.congr (Eventually.of_forall fun τ => ?_)
    simp
  have hexp : ((s : ℝ) : ℂ) = ((-(-s) : ℝ) : ℂ) := by norm_num
  have hint : Integrable (fun τ : ℝ => (z - (τ : ℂ)) ^ ((s : ℝ) : ℂ)) := by
    rw [hexp]
    refine (hweight.const_mul (kappa z ^ (-s))).mono'
      (continuous_cpow_sub hz _).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    exact norm_cpow_sub_le hNpos.le hz τ
  refine ⟨hint, ?_⟩
  have hc1 : ((s : ℝ) : ℂ) + 1 = (((s + 1 : ℝ)) : ℂ) := by push_cast; ring
  have hcne : ((s : ℝ) : ℂ) + 1 ≠ 0 := by
    rw [hc1]
    simp only [ne_eq, Complex.ofReal_eq_zero]
    intro h
    linarith
  have hderiv : ∀ τ : ℝ,
      HasDerivAt (fun r : ℝ => (-(((s : ℝ) : ℂ) + 1))⁻¹ * (z - (r : ℂ)) ^ (((s : ℝ) : ℂ) + 1))
        ((z - (τ : ℂ)) ^ ((s : ℝ) : ℂ)) τ := by
    intro τ
    have h := (hasDerivAt_cpow_sub_real (c := ((s : ℝ) : ℂ) + 1) hz τ).const_mul
      (-(((s : ℝ) : ℂ) + 1))⁻¹
    rw [show (((s : ℝ) : ℂ) + 1) - 1 = ((s : ℝ) : ℂ) from by ring] at h
    convert h using 1
    field_simp
  have hlimit : ∀ l : Filter ℝ, Tendsto (fun τ : ℝ => ‖z - (τ : ℂ)‖) l atTop →
      Tendsto (fun r : ℝ => (-(((s : ℝ) : ℂ) + 1))⁻¹ * (z - (r : ℂ)) ^ (((s : ℝ) : ℂ) + 1)) l
        (𝓝 0) := by
    intro l hl
    have hnorm : Tendsto (fun r : ℝ => ‖(z - (r : ℂ)) ^ (((s : ℝ) : ℂ) + 1)‖) l (𝓝 0) := by
      have hfun : (fun r : ℝ => ‖(z - (r : ℂ)) ^ (((s : ℝ) : ℂ) + 1)‖)
          = fun r : ℝ => ‖z - (r : ℂ)‖ ^ (s + 1) := by
        funext r
        rw [hc1, norm_cpow_ofReal (sub_ofReal_ne_zero hz r)]
      rw [hfun]
      have h := (tendsto_rpow_neg_atTop (y := -(s + 1)) (by linarith)).comp hl
      simpa [Function.comp_def] using h
    have h0 : Tendsto (fun r : ℝ => (z - (r : ℂ)) ^ (((s : ℝ) : ℂ) + 1)) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hnorm
    have h2 := h0.const_mul (-(((s : ℝ) : ℂ) + 1))⁻¹
    simpa using h2
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint
    (hlimit atBot (tendsto_norm_sub_ofReal_atBot z))
    (hlimit atTop (tendsto_norm_sub_ofReal_atTop z)), sub_self]

lemma pow_mul_cpow_expand {N : ℝ} {z : ℂ} (hz : z.im ≠ 0) (j : ℕ) (τ : ℝ) :
    (τ : ℂ) ^ j * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)
      = ∑ i ∈ Finset.range (j + 1), z ^ (j - i) * (-1 : ℂ) ^ i * (j.choose i : ℂ) *
          (z - (τ : ℂ)) ^ ((((i : ℝ) - N : ℝ)) : ℂ) := by
  have hne : z - (τ : ℂ) ≠ 0 := sub_ofReal_ne_zero hz τ
  have h1 : (τ : ℂ) ^ j = ∑ i ∈ Finset.range (j + 1),
      ((z - (τ : ℂ)) * (-1 : ℂ)) ^ i * z ^ (j - i) * (j.choose i : ℂ) := by
    rw [← add_pow]
    ring_nf
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (z - (τ : ℂ)) ^ i * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)
      = (z - (τ : ℂ)) ^ ((((i : ℝ) - N : ℝ)) : ℂ) := by
    rw [← Complex.cpow_natCast (z - (τ : ℂ)) i, ← Complex.cpow_add _ _ hne]
    congr 1
    push_cast
    ring
  calc ((z - (τ : ℂ)) * (-1 : ℂ)) ^ i * z ^ (j - i) * (j.choose i : ℂ) *
        (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)
      = z ^ (j - i) * (-1 : ℂ) ^ i * (j.choose i : ℂ) *
          ((z - (τ : ℂ)) ^ i * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)) := by
        rw [mul_pow]; ring
    _ = _ := by rw [e]

/-- **Kernel of `C_N` on monomials at a real order.**  `∫_ℝ τ^j (z-τ)^{-N} dτ = 0` whenever
`j + 2 < N` and `Im z ≠ 0`, the integral converging absolutely. -/
lemma integrable_and_integral_pow_mul_cpow {N : ℝ} {j : ℕ} (hj : (j : ℝ) + 2 < N) {z : ℂ}
    (hz : z.im ≠ 0) :
    Integrable (fun τ : ℝ => (τ : ℂ) ^ j * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)) ∧
      ∫ τ : ℝ, (τ : ℂ) ^ j * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ) = 0 := by
  have hfun : (fun τ : ℝ => (τ : ℂ) ^ j * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ))
      = fun τ : ℝ => ∑ i ∈ Finset.range (j + 1), z ^ (j - i) * (-1 : ℂ) ^ i * (j.choose i : ℂ) *
          (z - (τ : ℂ)) ^ ((((i : ℝ) - N : ℝ)) : ℂ) := by
    funext τ
    exact pow_mul_cpow_expand hz j τ
  have hsmall : ∀ i ∈ Finset.range (j + 1), ((i : ℝ) - N) < -1 := by
    intro i hi
    have hij : (i : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    linarith
  have hint : ∀ i ∈ Finset.range (j + 1), Integrable (fun τ : ℝ =>
      z ^ (j - i) * (-1 : ℂ) ^ i * (j.choose i : ℂ) *
        (z - (τ : ℂ)) ^ ((((i : ℝ) - N : ℝ)) : ℂ)) := by
    intro i hi
    exact (integral_cpow_sub_eq_zero (hsmall i hi) hz).1.const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [integral_const_mul, (integral_cpow_sub_eq_zero (hsmall i hi) hz).2, mul_zero]

/-- **Polynomial densities of degree `≤ N - 2` lie in the kernel of `C_N` at every real order.**
The real-order companion of `EvenLatticePositivity.integral_polynomial_mul_inv_pow_eq_zero`: for
`N > 0`, for every complex polynomial `P` all of whose surviving monomials have degree `k` with
`k + 1 < N - 1`, and for every `z` off the real axis, the integral `∫_ℝ P(τ) (z - τ)^{-N} dτ`
converges absolutely and vanishes.  The degree condition is stated through the coefficients and not
through `natDegree`, so that the zero polynomial and the boundary case are covered. -/
theorem integrable_and_integral_polynomial_mul_cpow_eq_zero {N : ℝ} (hN : 0 < N) (P : Polynomial ℂ)
    (hP : ∀ k : ℕ, P.coeff k ≠ 0 → (k : ℝ) + 1 < N - 1) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun τ : ℝ => P.eval (τ : ℂ) * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)) ∧
      ∫ τ : ℝ, P.eval (τ : ℂ) * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ) = 0 := by
  have _hN := hN
  have hterm : ∀ i : ℕ,
      Integrable (fun τ : ℝ => P.coeff i * ((τ : ℂ) ^ i * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)))
        ∧ ∫ τ : ℝ, P.coeff i * ((τ : ℂ) ^ i * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)) = 0 := by
    intro i
    by_cases h : P.coeff i = 0
    · simp [h]
    · obtain ⟨hi1, hi2⟩ :=
        integrable_and_integral_pow_mul_cpow (j := i) (by have := hP i h; linarith) hz
      exact ⟨hi1.const_mul _, by rw [integral_const_mul, hi2, mul_zero]⟩
  have hfun : (fun τ : ℝ => P.eval (τ : ℂ) * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)) = fun τ : ℝ =>
      ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * ((τ : ℂ) ^ i * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)) := by
    funext τ
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfun]
  refine ⟨integrable_finsetSum _ (fun i _ => (hterm i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hterm i).1)]
  exact Finset.sum_eq_zero fun i _ => (hterm i).2

end CauchyStieltjesUniversalPairs.BoundaryLineOne
