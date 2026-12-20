/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.BetaKernel

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Positivity of the product below the critical line

Let `M⁺_α(ℝ)` denote the class of positive Borel measures `μ` on `ℝ` with
`∫ (1 + |τ|)^{-α} dμ(τ) < ∞`, and let

```
C_α[μ](z) = ∫ (z - τ)^{-α} dμ(τ),    z ∈ ℂ ∖ ℝ
```

be the generalised Cauchy–Stieltjes transform of order `α > 0` (principal branches; `z - τ` never
meets the cut because `Im (z - τ) = Im z ≠ 0`).

This module proves the first positive half of the characterisation of universal exponent pairs:
for `α₁, α₂ > 0` with `α₁ + α₂ < 1` and **every** pair of measures
`μ₁ ∈ M⁺_{α₁}(ℝ)`, `μ₂ ∈ M⁺_{α₂}(ℝ)` there is `ν ∈ M⁺_{α₁+α₂}(ℝ)` with
`C_{α₁}[μ₁] C_{α₂}[μ₂] = C_{α₁+α₂}[ν]` off the real axis
(`exists_memM_cauchyStieltjes_mul_eq_of_sum_lt_one`).

The universal quantifier over the measures is the whole point: at a *fixed* pair of orders the
question is a question about measures, and for several restricted classes (two finite measures,
two measures supported in a common half line, one compactly supported measure) a positive answer
is available at *all* orders.  The theorem below covers the full class `M⁺_{α₁} × M⁺_{α₂}`, with
no support, finiteness or absolute-continuity restriction whatsoever.

## The construction

The representing measure is the push-forward

```
ν = (μ₁ ⊗ μ₂ ⊗ ρ_{α₁,α₂}) ∘ seg⁻¹,   seg (s, t, u) = s + u (t - s),
```

of the product of the two data measures with the Beta probability measure
`ρ_{α₁,α₂}(du) = B(α₂,α₁)^{-1} u^{α₂-1} (1-u)^{α₁-1} du` on `(0,1)`.  In the variable
`τ = s + u (t - s)` this is exactly the Euler kernel `eulerKernel α₁ α₂ s t` of `BetaKernel`,
superposed over `μ₁ ⊗ μ₂`; writing it as a push-forward of a *product* measure avoids any
case distinction between `s < t`, `s = t` and `s > t` and any measurability-of-kernels argument.

Two ingredients drive the proof.

* **The Euler identity** `integral_betaDensity_segment_of_im_ne_zero`:
  `∫₀¹ B(α₂,α₁)^{-1} u^{α₂-1}(1-u)^{α₁-1} (z - s - u(t-s))^{-(α₁+α₂)} du
     = (z-s)^{-α₁} (z-t)^{-α₂}`,
  obtained from the master identity `kernelIntegral_eq_kernelTarget` of `BetaKernel` by factoring
  the segment `u (z-t) + (1-u)(z-s) = (z-t) · (u + (1-u) (z-s)/(z-t))`.  The factorisation of the
  principal branch is legitimate because the quotient of the two half-plane points lies in the
  closed lower half plane once the point with the larger argument is the one factored out; this
  is what `hord` encodes in `cpow_segment_eq`.

* **The cone bound** `cone_bound`: for `z` in the open upper half plane, `arg (z - τ) ∈ (0, π)`,
  so `(z - τ)^{-N}` lies in the closed convex cone of half-angle `Nπ/2` about `e^{-iNπ/2}`; for
  `N < 1` that cone is proper and
  `cos(Nπ/2) ∫ |z - τ|^{-N} dρ ≤ |∫ (z - τ)^{-N} dρ|` for every positive `ρ`.  Applied to the
  Euler kernel and `z = i` this bounds the `M⁺_N` mass of the kernel by
  `sec(Nπ/2) (√2)^N (1+|s|)^{-α₁}(1+|t|)^{-α₂}`, and Tonelli finishes.

The constant `sec(Nπ/2)` blows up as `N ↑ 1`; that is not an artefact of the proof, since the
line `α₁ + α₂ = 1` is genuinely excluded.

## Declarations carried over from the earlier Bernstein–Cauchy–Stieltjes development

Two sector estimates are carried over verbatim (modulo the `(z + τ)^{-α} ↦ (z - τ)^{-α}` sign
convention and the spelling of the real exponent as a complex number):

* `cos_mul_integral_norm_le_norm_integral` from
  `OperatorTheoryNotes.CauchyProductPositivity.cos_mul_integral_norm_le_norm_integral`;
* `cos_mul_norm_le_re_cpow_neg` from
  `OperatorTheoryNotes.CauchyProductPositivity.cos_mul_norm_le_re_cpow_neg`.

`isLocallyFiniteMeasure_of_memM` is the real-order analogue of
`OperatorTheoryNotes.CauchyProductAllEvenCorners.isLocallyFiniteMeasure_of_integrable_weight`.
The kernel bound `feynman_kernel_bound` and the mass bound `feynman_mass_bound` of that
development are *not* reused: the first is tied to the base point `z = i` through
`feynman_identity_complex`, which is an identity at the single point `c = i` and does not reach
the domain `ℂ ∖ ℝ` needed here, and the second is an inequality between iterated `lintegral`s of
a kernel rather than a statement about measures.  Both are replaced by `cone_bound`, which is
proved at an arbitrary base point of the upper half plane.
-/

namespace CauchyStieltjesUniversalPairs.PositivityBelowOne

open Real MeasureTheory Set Filter Topology

open CauchyStieltjesUniversalPairs.BetaKernel

/-! ## The class `M⁺_α(ℝ)` and the generalised Cauchy–Stieltjes transform -/

/-- The order-`α` admissibility weight `(1 + |τ|)^{-α}`. -/
noncomputable def weight (α τ : ℝ) : ℝ := (1 + |τ|) ^ (-α)

lemma weight_pos (α τ : ℝ) : 0 < weight α τ :=
  Real.rpow_pos_of_pos (by positivity) _

lemma weight_nonneg (α τ : ℝ) : 0 ≤ weight α τ := (weight_pos α τ).le

lemma weight_le_one {α : ℝ} (hα : 0 ≤ α) (τ : ℝ) : weight α τ ≤ 1 := by
  refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
  have : (0 : ℝ) ≤ |τ| := abs_nonneg τ
  linarith

lemma continuous_weight (α : ℝ) : Continuous (weight α) := by
  have h : Continuous fun τ : ℝ => 1 + |τ| := continuous_const.add continuous_abs
  refine h.rpow_const fun x => Or.inl ?_
  show (1 : ℝ) + |x| ≠ 0
  positivity

/-- Membership in the class `M⁺_α(ℝ)`: a positive Borel measure with
`∫ (1 + |τ|)^{-α} dμ(τ) < ∞`.  No finiteness, support or absolute-continuity restriction. -/
def MemM (α : ℝ) (μ : Measure ℝ) : Prop := Integrable (weight α) μ

/-- The generalised Cauchy–Stieltjes transform `C_α[μ](z) = ∫ (z - τ)^{-α} dμ(τ)`. -/
noncomputable def cauchyStieltjes (α : ℝ) (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ τ : ℝ, (z - (τ : ℂ)) ^ ((-α : ℝ) : ℂ) ∂μ

/-- Measures of the class `M⁺_α` with `α ≥ 0` are locally finite, hence σ-finite.  Real-order
analogue of `isLocallyFiniteMeasure_of_integrable_weight` of the earlier development. -/
theorem isLocallyFiniteMeasure_of_memM {α : ℝ} (hα : 0 ≤ α) {μ : Measure ℝ} (h : MemM α μ) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  have hfin : ∫⁻ y, ENNReal.ofReal (weight α y) ∂μ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun y => weight_nonneg α y))).1 h.2
  set c : ℝ := (2 + |x|) ^ α with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  calc μ (Icc (x - 1) (x + 1)) = ∫⁻ _ in Icc (x - 1) (x + 1), 1 ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ y in Icc (x - 1) (x + 1), ENNReal.ofReal c * ENNReal.ofReal (weight α y) ∂μ := by
        refine setLIntegral_mono' measurableSet_Icc (fun y hy => ?_)
        rw [← ENNReal.ofReal_mul hcpos.le]
        refine ENNReal.one_le_ofReal.2 ?_
        have hy1 : |y| ≤ 1 + |x| := by
          have h1 := hy.1
          have h2 := hy.2
          have h3 := le_abs_self x
          have h4 := neg_abs_le x
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have hb : (0 : ℝ) < 1 + |y| := by positivity
        have hmono : (2 + |x|) ^ (-α) ≤ (1 + |y|) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hb (by linarith) (by linarith)
        have hinv : (2 + |x|) ^ α * (2 + |x|) ^ (-α) = 1 := by
          rw [← Real.rpow_add (by positivity)]
          simp
        calc (1 : ℝ) = (2 + |x|) ^ α * (2 + |x|) ^ (-α) := hinv.symm
          _ ≤ c * weight α y := by
              rw [hc, weight]
              exact mul_le_mul_of_nonneg_left hmono hcpos.le
    _ ≤ ∫⁻ y, ENNReal.ofReal c * ENNReal.ofReal (weight α y) ∂μ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (weight α y) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

lemma sigmaFinite_of_memM {α : ℝ} (hα : 0 ≤ α) {μ : Measure ℝ} (h : MemM α μ) :
    SigmaFinite μ :=
  haveI := isLocallyFiniteMeasure_of_memM hα h
  inferInstance

/-! ## Elementary bounds on `(z - τ)^{-α}` -/

lemma sub_ofReal_ne_zero {z : ℂ} (hz : z.im ≠ 0) (τ : ℝ) : z - (τ : ℂ) ≠ 0 := by
  intro h
  apply hz
  have h2 : (z - (τ : ℂ)).im = 0 := by rw [h]; simp
  simpa using h2

lemma mem_slitPlane_sub {z : ℂ} (hz : z.im ≠ 0) (τ : ℝ) : z - (τ : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hz))

lemma continuous_cpow_sub {z : ℂ} (hz : z.im ≠ 0) (c : ℂ) :
    Continuous (fun τ : ℝ => (z - (τ : ℂ)) ^ c) := by
  refine continuous_iff_continuousAt.2 fun τ => ?_
  have h1 : ContinuousAt (fun τ : ℝ => z - (τ : ℂ)) τ := by fun_prop
  have h2 : ContinuousAt ((fun x : ℂ => x ^ c) ∘ fun τ : ℝ => z - (τ : ℂ)) τ :=
    ContinuousAt.comp (continuousAt_cpow_const (mem_slitPlane_sub hz τ)) h1
  simpa [Function.comp_def] using h2

lemma norm_cpow_sub (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) (τ : ℝ) :
    ‖(z - (τ : ℂ)) ^ ((-α : ℝ) : ℂ)‖ = ‖z - (τ : ℂ)‖ ^ (-α) :=
  norm_cpow_ofReal (sub_ofReal_ne_zero hz τ) _

/-- `κ z = (1 + ‖z‖)/|Im z| + 1`, the constant in `1 + |τ| ≤ κ z ‖z - τ‖`. -/
noncomputable def kappa (z : ℂ) : ℝ := (1 + ‖z‖) / |z.im| + 1

lemma one_le_kappa (z : ℂ) : 1 ≤ kappa z := by
  have : 0 ≤ (1 + ‖z‖) / |z.im| := by positivity
  unfold kappa
  linarith

lemma kappa_pos (z : ℂ) : 0 < kappa z := lt_of_lt_of_le one_pos (one_le_kappa z)

lemma one_add_abs_le_kappa_mul_norm {z : ℂ} (hz : z.im ≠ 0) (τ : ℝ) :
    1 + |τ| ≤ kappa z * ‖z - (τ : ℂ)‖ := by
  have hy : 0 < |z.im| := abs_pos.2 hz
  have h1 : |z.im| ≤ ‖z - (τ : ℂ)‖ := by
    have := Complex.abs_im_le_norm (z - (τ : ℂ))
    simpa using this
  have h2 : |τ| ≤ ‖z‖ + ‖z - (τ : ℂ)‖ := by
    have h3 : ‖(τ : ℂ)‖ ≤ ‖z‖ + ‖z - (τ : ℂ)‖ := by
      have := norm_sub_le z (z - (τ : ℂ))
      simpa using this
    simpa using h3
  have h4 : (1 + ‖z‖) ≤ ((1 + ‖z‖) / |z.im|) * ‖z - (τ : ℂ)‖ := by
    have hfac : 0 ≤ (1 + ‖z‖) / |z.im| := by positivity
    have := mul_le_mul_of_nonneg_left h1 hfac
    calc (1 + ‖z‖) = ((1 + ‖z‖) / |z.im|) * |z.im| := by field_simp
      _ ≤ ((1 + ‖z‖) / |z.im|) * ‖z - (τ : ℂ)‖ := this
  unfold kappa
  nlinarith [norm_nonneg (z - (τ : ℂ))]

lemma norm_cpow_sub_le {α : ℝ} (hα : 0 ≤ α) {z : ℂ} (hz : z.im ≠ 0) (τ : ℝ) :
    ‖(z - (τ : ℂ)) ^ ((-α : ℝ) : ℂ)‖ ≤ kappa z ^ α * weight α τ := by
  have hκ : 0 < kappa z := kappa_pos z
  have hb : 0 < (1 + |τ|) / kappa z := by positivity
  have hle : (1 + |τ|) / kappa z ≤ ‖z - (τ : ℂ)‖ := by
    rw [div_le_iff₀ hκ, mul_comm]
    exact one_add_abs_le_kappa_mul_norm hz τ
  have hstep : ‖z - (τ : ℂ)‖ ^ (-α) ≤ ((1 + |τ|) / kappa z) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hb hle (by linarith)
  have hdiv : ((1 + |τ|) / kappa z) ^ (-α) = kappa z ^ α * weight α τ := by
    rw [Real.div_rpow (by positivity) hκ.le, weight, Real.rpow_neg hκ.le]
    field_simp
  rw [norm_cpow_sub α hz τ, ← hdiv]
  exact hstep

/-- The generalised Cauchy–Stieltjes integral converges absolutely for every `μ ∈ M⁺_α`. -/
theorem integrable_cpow_sub {α : ℝ} (hα : 0 ≤ α) {μ : Measure ℝ} (h : MemM α μ) {z : ℂ}
    (hz : z.im ≠ 0) : Integrable (fun τ : ℝ => (z - (τ : ℂ)) ^ ((-α : ℝ) : ℂ)) μ := by
  refine Integrable.mono' (h.const_mul (kappa z ^ α))
    (continuous_cpow_sub hz _).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  exact norm_cpow_sub_le hα hz τ

/-! ## The Euler identity on a segment, at a complex base point -/

/-- The principal `c`-th power factorises along the segment joining two points of the open upper
half plane, provided the point with the larger argument is the one factored out.  The hypothesis
`hord` says precisely that `ζ₁ / ζ₂` lies in the closed lower half plane. -/
theorem cpow_segment_eq {ζ₁ ζ₂ : ℂ} (h₁ : 0 < ζ₁.im) (h₂ : 0 < ζ₂.im)
    (hord : ζ₁.im * ζ₂.re ≤ ζ₁.re * ζ₂.im) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℂ) :
    ((u : ℂ) * ζ₂ + (1 - (u : ℂ)) * ζ₁) ^ c
      = ζ₂ ^ c * ((u : ℂ) + (1 - (u : ℂ)) * (ζ₁ / ζ₂)) ^ c := by
  have hζ₂0 : ζ₂ ≠ 0 := by
    intro h; rw [h] at h₂; simp at h₂
  set w : ℂ := ζ₁ / ζ₂ with hwdef
  have hns : 0 < Complex.normSq ζ₂ := Complex.normSq_pos.2 hζ₂0
  have hwim : w.im ≤ 0 := by
    rw [hwdef, Complex.div_im]
    rw [div_sub_div_same, div_nonpos_iff]
    exact Or.inr ⟨by linarith, hns.le⟩
  have hwre : w.im = 0 → 0 < w.re := by
    intro h0
    have hmul : w * ζ₂ = ζ₁ := div_mul_cancel₀ _ hζ₂0
    have him : w.re * ζ₂.im = ζ₁.im := by
      have := congrArg Complex.im hmul
      rw [Complex.mul_im, h0] at this
      simpa using this
    nlinarith
  -- the factor `u + (1-u) w`
  set ξ : ℂ := (u : ℂ) + (1 - (u : ℂ)) * w with hξdef
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hξim : ξ.im = (1 - u) * w.im := by
    rw [hξdef]
    simp [Complex.add_im, Complex.mul_im]
  have hξre : ξ.re = u + (1 - u) * w.re := by
    rw [hξdef]
    simp [Complex.add_re, Complex.mul_re]
  have hξcase : ξ.im < 0 ∨ (ξ.im = 0 ∧ 0 < ξ.re) := by
    rcases hwim.lt_or_eq with hlt | heq
    · exact Or.inl (by rw [hξim]; exact mul_neg_of_pos_of_neg hu1 hlt)
    · have h0 : w.im = 0 := heq.symm ▸ rfl
      refine Or.inr ⟨by rw [hξim, h0]; ring, ?_⟩
      have := hwre h0
      rw [hξre]
      nlinarith
  have hξslit : ξ ∈ Complex.slitPlane := by
    rcases hξcase with h | ⟨_, h⟩
    · exact Complex.mem_slitPlane_iff.2 (Or.inr h.ne)
    · exact Complex.mem_slitPlane_iff.2 (Or.inl h)
  have hξ0 : ξ ≠ 0 := Complex.slitPlane_ne_zero hξslit
  have hargξ : ξ.arg ≤ 0 := by
    rcases hξcase with h | ⟨h1, h2⟩
    · exact (Complex.arg_neg_iff.2 h).le
    · exact le_of_eq (Complex.arg_eq_zero_iff.2 ⟨h2.le, h1⟩)
  have hargζ₂pos : 0 < ζ₂.arg := by
    rcases (Complex.arg_nonneg_iff.2 h₂.le).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 h₂.ne'
  have hargζ₂lt : ζ₂.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr h₂.ne')
  have hmem : ζ₂.arg + ξ.arg ∈ Ioc (-π) π := by
    refine ⟨by linarith [Complex.neg_pi_lt_arg ξ], by linarith⟩
  have hprod : (u : ℂ) * ζ₂ + (1 - (u : ℂ)) * ζ₁ = ζ₂ * ξ := by
    rw [hξdef, hwdef]
    field_simp
  rw [hprod, Complex.mul_cpow hmem c]

/-- `(ζ₁/ζ₂)^c = ζ₁^c (ζ₂^c)⁻¹` for two points of the open upper half plane. -/
theorem cpow_div_eq {ζ₁ ζ₂ : ℂ} (h₁ : 0 < ζ₁.im) (h₂ : 0 < ζ₂.im) (c : ℂ) :
    (ζ₁ / ζ₂) ^ c = ζ₁ ^ c * (ζ₂ ^ c)⁻¹ := by
  have hargζ₁pos : 0 < ζ₁.arg := by
    rcases (Complex.arg_nonneg_iff.2 h₁.le).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 h₁.ne'
  have hargζ₂pos : 0 < ζ₂.arg := by
    rcases (Complex.arg_nonneg_iff.2 h₂.le).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 h₂.ne'
  have hargζ₁lt : ζ₁.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr h₁.ne')
  have hargζ₂lt : ζ₂.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr h₂.ne')
  have hne : ζ₂.arg ≠ π := ne_of_lt hargζ₂lt
  have hinvarg : (ζ₂⁻¹).arg = -ζ₂.arg := by
    rw [Complex.arg_inv]
    simp [hne]
  have hmem : ζ₁.arg + (ζ₂⁻¹).arg ∈ Ioc (-π) π := by
    rw [hinvarg]
    exact ⟨by linarith, by linarith⟩
  rw [div_eq_mul_inv, Complex.mul_cpow hmem c, Complex.inv_cpow _ _ hne]

/-- **The Euler segment identity at a complex base point.**  For `a, b > 0` and two points
`ζ₁, ζ₂` of the open upper half plane with `arg ζ₁ ≤ arg ζ₂` (encoded as `hord`),
`∫₀¹ u^{a-1}(1-u)^{b-1} (u ζ₂ + (1-u) ζ₁)^{-(a+b)} du = B(a,b) ζ₁^{-b} ζ₂^{-a}`. -/
theorem integral_betaDensity_segment_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ζ₁ ζ₂ : ℂ}
    (h₁ : 0 < ζ₁.im) (h₂ : 0 < ζ₂.im) (hord : ζ₁.im * ζ₂.re ≤ ζ₁.re * ζ₂.im) :
    ∫ u in Ioo (0 : ℝ) 1, (betaDensity a b u : ℂ) *
        ((u : ℂ) * ζ₂ + (1 - (u : ℂ)) * ζ₁) ^ ((-(a + b) : ℝ) : ℂ)
      = (eulerBeta a b : ℂ) * ζ₁ ^ ((-b : ℝ) : ℂ) * ζ₂ ^ ((-a : ℝ) : ℂ) := by
  have hζ₁0 : ζ₁ ≠ 0 := by intro h; rw [h] at h₁; simp at h₁
  have hζ₂0 : ζ₂ ≠ 0 := by intro h; rw [h] at h₂; simp at h₂
  have hwslit : (ζ₁ / ζ₂) ∈ Complex.slitPlane := by
    have hns : 0 < Complex.normSq ζ₂ := Complex.normSq_pos.2 hζ₂0
    have hwim : (ζ₁ / ζ₂).im ≤ 0 := by
      rw [Complex.div_im, div_sub_div_same, div_nonpos_iff]
      exact Or.inr ⟨by linarith, hns.le⟩
    rcases hwim.lt_or_eq with hlt | heq
    · exact Complex.mem_slitPlane_iff.2 (Or.inr hlt.ne)
    · have h0 : (ζ₁ / ζ₂).im = 0 := heq.symm ▸ rfl
      have hmul : (ζ₁ / ζ₂) * ζ₂ = ζ₁ := div_mul_cancel₀ _ hζ₂0
      have him : (ζ₁ / ζ₂).re * ζ₂.im = ζ₁.im := by
        have := congrArg Complex.im hmul
        rw [Complex.mul_im, h0] at this
        simpa using this
      have : 0 < (ζ₁ / ζ₂).re := by nlinarith
      exact Complex.mem_slitPlane_iff.2 (Or.inl this)
  have hcong : ∀ u ∈ Ioo (0 : ℝ) 1, (betaDensity a b u : ℂ) *
      ((u : ℂ) * ζ₂ + (1 - (u : ℂ)) * ζ₁) ^ ((-(a + b) : ℝ) : ℂ)
      = ζ₂ ^ ((-(a + b) : ℝ) : ℂ) *
          ((betaDensity a b u : ℂ) *
            ((u : ℂ) + (1 - (u : ℂ)) * (ζ₁ / ζ₂)) ^ ((-(a + b) : ℝ) : ℂ)) := by
    intro u hu
    rw [cpow_segment_eq h₁ h₂ hord hu]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcong, integral_const_mul]
  have hk : ∫ u in Ioo (0 : ℝ) 1,
      (betaDensity a b u : ℂ) * ((u : ℂ) + (1 - (u : ℂ)) * (ζ₁ / ζ₂)) ^ ((-(a + b) : ℝ) : ℂ)
      = (eulerBeta a b : ℂ) * (ζ₁ / ζ₂) ^ ((-b : ℝ) : ℂ) := by
    have := kernelIntegral_eq_kernelTarget ha hb hwslit
    rwa [kernelIntegral, kernelTarget] at this
  rw [hk, cpow_div_eq h₁ h₂]
  have hsplit : ζ₂ ^ ((-(a + b) : ℝ) : ℂ) = ζ₂ ^ ((-a : ℝ) : ℂ) * ζ₂ ^ ((-b : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hζ₂0]
    congr 1
    push_cast
    ring
  have hne : ζ₂ ^ ((-b : ℝ) : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hζ₂0)
  rw [hsplit, show (ζ₂ ^ ((-a : ℝ) : ℂ) * ζ₂ ^ ((-b : ℝ) : ℂ)) *
        ((eulerBeta a b : ℂ) * (ζ₁ ^ ((-b : ℝ) : ℂ) * (ζ₂ ^ ((-b : ℝ) : ℂ))⁻¹))
      = ((eulerBeta a b : ℂ) * ζ₁ ^ ((-b : ℝ) : ℂ) * ζ₂ ^ ((-a : ℝ) : ℂ)) *
          (ζ₂ ^ ((-b : ℝ) : ℂ) * (ζ₂ ^ ((-b : ℝ) : ℂ))⁻¹) from by ring,
    mul_inv_cancel₀ hne, mul_one]

/-- Reflection `u ↦ 1 - u` of the unit interval. -/
lemma image_one_sub_Ioo : (fun u : ℝ => 1 - u) '' (Ioo (0 : ℝ) 1) = Ioo (0 : ℝ) 1 := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · intro hv
    exact ⟨1 - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, by ring⟩

lemma integral_Ioo_unit_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ u in Ioo (0 : ℝ) 1, f (1 - u) = ∫ u in Ioo (0 : ℝ) 1, f u := by
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := fun u : ℝ => 1 - u) (f' := fun _ : ℝ => (-1 : ℝ)) (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo (fun u _ => ((hasDerivAt_id u).const_sub 1).hasDerivWithinAt)
    (fun u _ v _ h => by simpa using h) f
  rw [image_one_sub_Ioo] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  norm_num

lemma betaDensity_one_sub (a b u : ℝ) : betaDensity a b (1 - u) = betaDensity b a u := by
  unfold betaDensity
  rw [show (1 : ℝ) - (1 - u) = u by ring]
  ring

/-- **The Euler identity (E) on a segment, upper half plane.**  For all real `s, t` and `Im z > 0`,
`∫₀¹ u^{α₂-1}(1-u)^{α₁-1} (z - s - u(t-s))^{-(α₁+α₂)} du
  = B(α₂,α₁) (z-s)^{-α₁} (z-t)^{-α₂}`. -/
theorem integral_betaDensity_segment {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (s t : ℝ) {z : ℂ}
    (hz : 0 < z.im) :
    ∫ u in Ioo (0 : ℝ) 1, (betaDensity α₂ α₁ u : ℂ) *
        (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
      = (eulerBeta α₂ α₁ : ℂ) * (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ) *
          (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ) := by
  have him : ∀ r : ℝ, (z - (r : ℂ)).im = z.im := by intro r; simp
  rcases le_or_gt s t with hst | hts
  · -- `arg (z - s) ≤ arg (z - t)`
    have hord : (z - (s : ℂ)).im * (z - (t : ℂ)).re ≤ (z - (s : ℂ)).re * (z - (t : ℂ)).im := by
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      nlinarith
    have hmain := integral_betaDensity_segment_cpow h₂ h₁
      (ζ₁ := z - (s : ℂ)) (ζ₂ := z - (t : ℂ)) (by rw [him]; exact hz) (by rw [him]; exact hz) hord
    rw [show α₂ + α₁ = α₁ + α₂ from by ring] at hmain
    rw [← hmain]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    congr 2
    push_cast
    ring
  · -- `arg (z - t) ≤ arg (z - s)`; reflect `u ↦ 1 - u`
    have hord : (z - (t : ℂ)).im * (z - (s : ℂ)).re ≤ (z - (t : ℂ)).re * (z - (s : ℂ)).im := by
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      nlinarith
    have hmain := integral_betaDensity_segment_cpow h₁ h₂
      (ζ₁ := z - (t : ℂ)) (ζ₂ := z - (s : ℂ)) (by rw [him]; exact hz) (by rw [him]; exact hz) hord
    rw [← integral_Ioo_unit_reflect (fun u : ℝ => (betaDensity α₂ α₁ u : ℂ) *
      (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ))]
    rw [show (eulerBeta α₂ α₁ : ℂ) * (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ) *
        (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ)
      = (eulerBeta α₁ α₂ : ℂ) * (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ) *
        (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ) from by
      rw [eulerBeta_comm h₂ h₁]; ring]
    rw [← hmain]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [betaDensity_one_sub]
    congr 2
    push_cast
    ring

/-- **The Euler identity (E) on a segment, both half planes.** -/
theorem integral_betaDensity_segment_of_im_ne_zero {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (s t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ u in Ioo (0 : ℝ) 1, (betaDensity α₂ α₁ u : ℂ) *
        (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
      = (eulerBeta α₂ α₁ : ℂ) * (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ) *
          (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ) := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · -- lower half plane: conjugate the upper half plane identity
    set z' : ℂ := (starRingEnd ℂ) z with hz'
    have hz'im : 0 < z'.im := by rw [hz']; simpa using hneg
    have hconj : ∀ r : ℝ, ∀ c : ℝ,
        (z - (r : ℂ)) ^ ((c : ℝ) : ℂ) = (starRingEnd ℂ) ((z' - (r : ℂ)) ^ ((c : ℝ) : ℂ)) := by
      intro r c
      have hx : (z' - (r : ℂ)).arg ≠ π := by
        intro h
        have := (Complex.arg_eq_pi_iff.1 h).2
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
        exact absurd this hz'im.ne'
      have hcc : (starRingEnd ℂ) (z' - (r : ℂ)) = z - (r : ℂ) := by
        rw [hz']
        simp
      have := Complex.conj_cpow (z' - (r : ℂ)) ((c : ℝ) : ℂ) hx
      rw [hcc] at this
      simpa using this
    have hmain := integral_betaDensity_segment h₁ h₂ s t hz'im
    have hL : ∫ u in Ioo (0 : ℝ) 1, (betaDensity α₂ α₁ u : ℂ) *
        (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
        = (starRingEnd ℂ) (∫ u in Ioo (0 : ℝ) 1, (betaDensity α₂ α₁ u : ℂ) *
            (z' - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) := by
      rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      rw [hconj (s + u * (t - s)) (-(α₁ + α₂)), map_mul]
      simp
    rw [hL, hmain, map_mul, map_mul]
    rw [← hconj s (-α₁), ← hconj t (-α₂)]
    simp
  · exact integral_betaDensity_segment h₁ h₂ s t hpos

/-! ## The cone bound -/

/-- Carried over from the earlier development
(`OperatorTheoryNotes.CauchyProductPositivity.cos_mul_integral_norm_le_norm_integral`).  If all
values of `f` lie in a sector, `δ ‖f x‖ ≤ Re (c f x)` with `‖c‖ = 1`, then `δ ∫ ‖f‖ ≤ ‖∫ f‖`. -/
theorem cos_mul_integral_norm_le_norm_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) {c : ℂ} (hc : ‖c‖ = 1) {δ : ℝ}
    (hsec : ∀ᵐ x ∂μ, δ * ‖f x‖ ≤ (c * f x).re) :
    δ * ∫ x, ‖f x‖ ∂μ ≤ ‖∫ x, f x ∂μ‖ := by
  have hcf : Integrable (fun x => c * f x) μ := hf.const_mul c
  calc δ * ∫ x, ‖f x‖ ∂μ = ∫ x, δ * ‖f x‖ ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ x, (c * f x).re ∂μ := integral_mono_ae (hf.norm.const_mul δ) hcf.re hsec
    _ = (∫ x, c * f x ∂μ).re := integral_re hcf
    _ = (c * ∫ x, f x ∂μ).re := by rw [integral_const_mul]
    _ ≤ ‖c * ∫ x, f x ∂μ‖ := Complex.re_le_norm _
    _ = ‖∫ x, f x ∂μ‖ := by rw [norm_mul, hc, one_mul]

/-- Carried over from the earlier development
(`OperatorTheoryNotes.CauchyProductPositivity.cos_mul_norm_le_re_cpow_neg`).  For `Im w > 0` and
`0 ≤ α ≤ 1` the value `w^{-α}` lies in the closed cone of half-angle `πα/2` about `e^{-iπα/2}`. -/
theorem cos_mul_norm_le_re_cpow_neg {w : ℂ} (hw : 0 < w.im) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    Real.cos (π * α / 2) * ‖w ^ ((-α : ℝ) : ℂ)‖
      ≤ (Complex.exp (((π * α / 2 : ℝ) : ℂ) * Complex.I) * w ^ ((-α : ℝ) : ℂ)).re := by
  have hcast : ((-α : ℝ) : ℂ) = -(α : ℂ) := by push_cast; ring
  rw [hcast]
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  have harg0 : 0 < Complex.arg w := by
    rcases (Complex.arg_nonneg_iff.2 hw.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have := Complex.arg_eq_zero_iff.1 h.symm
      linarith [this.2]
  have hargpi : Complex.arg w < π := Complex.arg_lt_pi_iff.2 (Or.inr hw.ne')
  rw [Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_add]
  set θ : ℝ := π * α / 2 - α * Complex.arg w with hθ
  have hre : ((π * α / 2 : ℝ) : ℂ) * Complex.I + Complex.log w * -(α : ℂ)
      = ((-α * Real.log ‖w‖ : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hθ] <;> ring
  rw [hre]
  have hL : ‖Complex.exp (Complex.log w * -(α : ℂ))‖ = Real.exp (-α * Real.log ‖w‖) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.log_re]; ring
  have hR : (Complex.exp (((-α * Real.log ‖w‖ : ℝ) : ℂ) + (θ : ℂ) * Complex.I)).re
      = Real.exp (-α * Real.log ‖w‖) * Real.cos θ := by
    rw [Complex.exp_re]; simp
  rw [hL, hR]
  have key : Real.cos (π * α / 2) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
    · nlinarith [Real.pi_pos]
    · rw [abs_le]; constructor <;> nlinarith [Real.pi_pos]
  rw [mul_comm (Real.cos (π * α / 2))]
  exact mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

lemma measurable_segment_integrand (α₁ α₂ : ℝ) (s t : ℝ) (z : ℂ) :
    Measurable (fun u : ℝ => (betaDensity α₂ α₁ u : ℂ) *
      (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) := by
  unfold betaDensity
  fun_prop

/-- **The cone bound (C).**  For `α₁, α₂ > 0` with `α₁ + α₂ ≤ 1`, every real `s, t` and every `z`
in the open upper half plane,
`cos(Nπ/2) ∫₀¹ u^{α₂-1}(1-u)^{α₁-1} |z - s - u(t-s)|^{-N} du ≤ B(α₂,α₁) |z-s|^{-α₁} |z-t|^{-α₂}`,
`N = α₁ + α₂`.  This is the half-angle `Nπ/2 < π/2` statement: for `Im z > 0` all the values
`(z - τ)^{-N}` lie in one proper convex cone, so no cancellation can occur. -/
theorem cone_bound {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hN : α₁ + α₂ ≤ 1) (s t : ℝ) {z : ℂ}
    (hz : 0 < z.im) :
    Real.cos (π * (α₁ + α₂) / 2) *
        ∫ u in Ioo (0 : ℝ) 1,
          betaDensity α₂ α₁ u * ‖z - ((s + u * (t - s) : ℝ) : ℂ)‖ ^ (-(α₁ + α₂))
      ≤ eulerBeta α₂ α₁ * (‖z - (s : ℂ)‖ ^ (-α₁) * ‖z - (t : ℂ)‖ ^ (-α₂)) := by
  set N : ℝ := α₁ + α₂ with hNdef
  have hN0 : 0 < N := by rw [hNdef]; linarith
  have hzne : z.im ≠ 0 := hz.ne'
  set F : ℝ → ℂ := fun u => (betaDensity α₂ α₁ u : ℂ) *
    (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-N : ℝ) : ℂ) with hFdef
  have hnormF : ∀ u ∈ Ioo (0 : ℝ) 1,
      ‖F u‖ = betaDensity α₂ α₁ u * ‖z - ((s + u * (t - s) : ℝ) : ℂ)‖ ^ (-N) := by
    intro u hu
    rw [hFdef]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaDensity_nonneg hu),
      norm_cpow_sub N hzne]
  have hbound : ∀ u : ℝ, ‖z - ((s + u * (t - s) : ℝ) : ℂ)‖ ^ (-N) ≤ z.im ^ (-N) := by
    intro u
    have h1 : z.im ≤ ‖z - ((s + u * (t - s) : ℝ) : ℂ)‖ := by
      have := Complex.abs_im_le_norm (z - ((s + u * (t - s) : ℝ) : ℂ))
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      exact le_trans (le_abs_self z.im) this
    exact Real.rpow_le_rpow_of_nonpos hz h1 (by linarith)
  have hintF : Integrable F (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.mono' ((integrableOn_betaDensity h₂ h₁).mul_const (z.im ^ (-N)))
      (measurable_segment_integrand α₁ α₂ s t z).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [hnormF u hu]
    exact mul_le_mul_of_nonneg_left (hbound u) (betaDensity_nonneg hu)
  have hc : ‖Complex.exp (((π * N / 2 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hsec : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Real.cos (π * N / 2) * ‖F u‖
        ≤ (Complex.exp (((π * N / 2 : ℝ) : ℂ) * Complex.I) * F u).re := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hd := betaDensity_nonneg (a := α₂) (b := α₁) hu
    have hkey := cos_mul_norm_le_re_cpow_neg
      (w := z - ((s + u * (t - s) : ℝ) : ℂ)) (by simpa using hz) hN0.le (by rw [hNdef]; linarith)
    rw [hFdef]
    simp only
    rw [show Complex.exp (((π * N / 2 : ℝ) : ℂ) * Complex.I) *
          ((betaDensity α₂ α₁ u : ℂ) * (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-N : ℝ) : ℂ))
        = (betaDensity α₂ α₁ u : ℂ) * (Complex.exp (((π * N / 2 : ℝ) : ℂ) * Complex.I) *
            (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-N : ℝ) : ℂ)) from by ring,
      Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hkey hd
  have hmain := cos_mul_integral_norm_le_norm_integral hintF hc hsec
  have heval : ∫ u in Ioo (0 : ℝ) 1, F u
      = (eulerBeta α₂ α₁ : ℂ) * (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ) *
          (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ) := integral_betaDensity_segment h₁ h₂ s t hz
  have hnormEval : ‖∫ u in Ioo (0 : ℝ) 1, F u‖
      = eulerBeta α₂ α₁ * (‖z - (s : ℂ)‖ ^ (-α₁) * ‖z - (t : ℂ)‖ ^ (-α₂)) := by
    rw [heval, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (eulerBeta_nonneg α₂ α₁), norm_cpow_sub α₁ hzne,
      norm_cpow_sub α₂ hzne, mul_assoc]
  have hcongI : ∫ u in Ioo (0 : ℝ) 1, ‖F u‖
      = ∫ u in Ioo (0 : ℝ) 1,
          betaDensity α₂ α₁ u * ‖z - ((s + u * (t - s) : ℝ) : ℂ)‖ ^ (-N) :=
    setIntegral_congr_fun measurableSet_Ioo hnormF
  rw [← hnormEval, ← hcongI]
  exact hmain

/-! ## The weighted mass of the Euler kernel -/

lemma norm_I_sub_sq (σ : ℝ) : ‖Complex.I - (σ : ℂ)‖ ^ 2 = σ ^ 2 + 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma norm_I_sub_pos (σ : ℝ) : 0 < ‖Complex.I - (σ : ℂ)‖ := by
  have h : 0 < ‖Complex.I - (σ : ℂ)‖ ^ 2 := by rw [norm_I_sub_sq]; positivity
  exact lt_of_le_of_ne (norm_nonneg _) fun h0 => by rw [← h0] at h; simp at h

lemma norm_I_sub_le (σ : ℝ) : ‖Complex.I - (σ : ℂ)‖ ≤ 1 + |σ| := by
  have h1 := norm_I_sub_sq σ
  have h2 : ‖Complex.I - (σ : ℂ)‖ ^ 2 ≤ (1 + |σ|) ^ 2 := by
    rw [h1]
    nlinarith [sq_abs σ, abs_nonneg σ]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

lemma one_add_abs_le_sqrt_two_mul_norm_I_sub (σ : ℝ) :
    1 + |σ| ≤ Real.sqrt 2 * ‖Complex.I - (σ : ℂ)‖ := by
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (1 + |σ|) ^ 2 ≤ (Real.sqrt 2 * ‖Complex.I - (σ : ℂ)‖) ^ 2 := by
    rw [mul_pow, h22, norm_I_sub_sq]
    nlinarith [sq_abs σ, sq_nonneg (|σ| - 1)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2

/-- **The weighted mass bound for the Euler kernel.**  For `α₁ + α₂ < 1`,
`∫₀¹ u^{α₂-1}(1-u)^{α₁-1} (1 + |s + u(t-s)|)^{-N} du
  ≤ B(α₂,α₁) (√2)^N sec(Nπ/2) (1+|s|)^{-α₁} (1+|t|)^{-α₂}`, uniformly in `s, t`.  This is the
cone bound at the base point `z = i`. -/
theorem segment_weight_bound {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hN : α₁ + α₂ < 1)
    (s t : ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, betaDensity α₂ α₁ u * weight (α₁ + α₂) (s + u * (t - s))
      ≤ eulerBeta α₂ α₁ * Real.sqrt 2 ^ (α₁ + α₂) / Real.cos (π * (α₁ + α₂) / 2) *
          (weight α₁ s * weight α₂ t) := by
  set N : ℝ := α₁ + α₂ with hNdef
  have hN0 : 0 < N := by rw [hNdef]; linarith
  have hcos : 0 < Real.cos (π * N / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  have hzI : (0 : ℝ) < Complex.I.im := by simp
  have hcone := cone_bound h₁ h₂ (by rw [hNdef] at *; linarith) s t hzI
  -- compare the weight with the norm on the left
  have hleft : ∫ u in Ioo (0 : ℝ) 1, betaDensity α₂ α₁ u * weight N (s + u * (t - s))
      ≤ ∫ u in Ioo (0 : ℝ) 1,
          betaDensity α₂ α₁ u * ‖Complex.I - ((s + u * (t - s) : ℝ) : ℂ)‖ ^ (-N) := by
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (betaDensity_nonneg hu) (weight_nonneg _ _)
    · refine Integrable.mono' ((integrableOn_betaDensity h₂ h₁).mul_const
        (Complex.I.im ^ (-N))) ?_ ?_
      · have : Measurable (fun u : ℝ => betaDensity α₂ α₁ u *
            ‖Complex.I - ((s + u * (t - s) : ℝ) : ℂ)‖ ^ (-N)) := by
          unfold betaDensity
          fun_prop
        exact this.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hd := betaDensity_nonneg (a := α₂) (b := α₁) hu
        have hb : ‖Complex.I - ((s + u * (t - s) : ℝ) : ℂ)‖ ^ (-N) ≤ Complex.I.im ^ (-N) := by
          refine Real.rpow_le_rpow_of_nonpos hzI ?_ (by linarith)
          have := Complex.abs_im_le_norm (Complex.I - ((s + u * (t - s) : ℝ) : ℂ))
          simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
          exact le_trans (le_abs_self _) this
        rw [Real.norm_of_nonneg (mul_nonneg hd (Real.rpow_nonneg (norm_nonneg _) _))]
        exact mul_le_mul_of_nonneg_left hb hd
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hu)
      rw [weight]
      exact Real.rpow_le_rpow_of_nonpos (norm_I_sub_pos _) (norm_I_sub_le _) (by linarith)
  -- compare the norms with the weights on the right
  have hr : ∀ (β : ℝ) (r : ℝ), 0 ≤ β →
      ‖Complex.I - (r : ℂ)‖ ^ (-β) ≤ Real.sqrt 2 ^ β * weight β r := by
    intro β r hβ
    have hb : 0 < (1 + |r|) / Real.sqrt 2 := by positivity
    have hle : (1 + |r|) / Real.sqrt 2 ≤ ‖Complex.I - (r : ℂ)‖ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2)]
      have := one_add_abs_le_sqrt_two_mul_norm_I_sub r
      linarith [this]
    have hstep : ‖Complex.I - (r : ℂ)‖ ^ (-β) ≤ ((1 + |r|) / Real.sqrt 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hb hle (by linarith)
    have hdiv : ((1 + |r|) / Real.sqrt 2) ^ (-β) = Real.sqrt 2 ^ β * weight β r := by
      rw [Real.div_rpow (by positivity) (by positivity), weight,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ Real.sqrt 2)]
      field_simp
    rw [← hdiv]
    exact hstep
  have hsq : Real.sqrt 2 ^ α₁ * Real.sqrt 2 ^ α₂ = Real.sqrt 2 ^ N := by
    rw [hNdef, Real.rpow_add (by positivity)]
  have hright : eulerBeta α₂ α₁ * (‖Complex.I - (s : ℂ)‖ ^ (-α₁) * ‖Complex.I - (t : ℂ)‖ ^ (-α₂))
      ≤ eulerBeta α₂ α₁ * Real.sqrt 2 ^ N * (weight α₁ s * weight α₂ t) := by
    have hB := eulerBeta_nonneg α₂ α₁
    have h1' := hr α₁ s h₁.le
    have h2' := hr α₂ t h₂.le
    have hp1 : 0 ≤ ‖Complex.I - (s : ℂ)‖ ^ (-α₁) := Real.rpow_nonneg (norm_nonneg _) _
    have hp2 : 0 ≤ ‖Complex.I - (t : ℂ)‖ ^ (-α₂) := Real.rpow_nonneg (norm_nonneg _) _
    have hq1 : 0 ≤ Real.sqrt 2 ^ α₁ * weight α₁ s := by
      have : 0 ≤ Real.sqrt 2 ^ α₁ := Real.rpow_nonneg (by positivity) _
      exact mul_nonneg this (weight_nonneg _ _)
    calc eulerBeta α₂ α₁ * (‖Complex.I - (s : ℂ)‖ ^ (-α₁) * ‖Complex.I - (t : ℂ)‖ ^ (-α₂))
        ≤ eulerBeta α₂ α₁ * ((Real.sqrt 2 ^ α₁ * weight α₁ s) *
            (Real.sqrt 2 ^ α₂ * weight α₂ t)) := by
          refine mul_le_mul_of_nonneg_left ?_ hB
          exact mul_le_mul h1' h2' hp2 hq1
      _ = eulerBeta α₂ α₁ * Real.sqrt 2 ^ N * (weight α₁ s * weight α₂ t) := by
          rw [← hsq]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hcos, mul_comm]
  calc Real.cos (π * N / 2) *
        ∫ u in Ioo (0 : ℝ) 1, betaDensity α₂ α₁ u * weight N (s + u * (t - s))
      ≤ Real.cos (π * N / 2) * ∫ u in Ioo (0 : ℝ) 1,
          betaDensity α₂ α₁ u * ‖Complex.I - ((s + u * (t - s) : ℝ) : ℂ)‖ ^ (-N) :=
        mul_le_mul_of_nonneg_left hleft hcos.le
    _ ≤ eulerBeta α₂ α₁ * (‖Complex.I - (s : ℂ)‖ ^ (-α₁) * ‖Complex.I - (t : ℂ)‖ ^ (-α₂)) :=
        hcone
    _ ≤ eulerBeta α₂ α₁ * Real.sqrt 2 ^ N * (weight α₁ s * weight α₂ t) := hright

/-! ## The representing measure -/

/-- The Beta probability measure `B(α₂,α₁)^{-1} u^{α₂-1} (1-u)^{α₁-1} du` on `(0,1)`. -/
noncomputable def betaProbability (α₁ α₂ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
    (fun u => ENNReal.ofReal ((eulerBeta α₂ α₁)⁻¹ * betaDensity α₂ α₁ u))

lemma measurable_betaProbDensity (α₁ α₂ : ℝ) :
    Measurable (fun u : ℝ => ((eulerBeta α₂ α₁)⁻¹ * betaDensity α₂ α₁ u).toNNReal) := by
  have h : Measurable (fun u : ℝ => (eulerBeta α₂ α₁)⁻¹ * betaDensity α₂ α₁ u) := by
    unfold betaDensity
    fun_prop
  exact h.real_toNNReal

lemma betaProbDensity_nonneg {α₁ α₂ u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (eulerBeta α₂ α₁)⁻¹ * betaDensity α₂ α₁ u :=
  mul_nonneg (inv_nonneg.2 (eulerBeta_nonneg _ _)) (betaDensity_nonneg hu)

lemma isFiniteMeasure_betaProbability {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    IsFiniteMeasure (betaProbability α₁ α₂) := by
  have hi : IntegrableOn (fun u : ℝ => (eulerBeta α₂ α₁)⁻¹ * betaDensity α₂ α₁ u)
      (Ioo (0 : ℝ) 1) := (integrableOn_betaDensity h₂ h₁).const_mul _
  exact isFiniteMeasure_withDensity_ofReal hi.2

lemma integral_betaProbability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α₁ α₂ : ℝ) (g : ℝ → E) :
    ∫ u, g u ∂(betaProbability α₁ α₂)
      = ∫ u in Ioo (0 : ℝ) 1, ((eulerBeta α₂ α₁)⁻¹ * betaDensity α₂ α₁ u) • g u := by
  rw [betaProbability,
    show (fun u : ℝ => ENNReal.ofReal ((eulerBeta α₂ α₁)⁻¹ * betaDensity α₂ α₁ u))
        = (fun u : ℝ => ((((eulerBeta α₂ α₁)⁻¹ * betaDensity α₂ α₁ u).toNNReal : NNReal) :
            ENNReal)) from rfl,
    integral_withDensity_eq_integral_smul (measurable_betaProbDensity α₁ α₂)]
  refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
  rw [NNReal.smul_def, Real.coe_toNNReal _ (betaProbDensity_nonneg hu)]

/-- The constant `(√2)^N sec(Nπ/2)` of the mass bound. -/
noncomputable def segConst (α₁ α₂ : ℝ) : ℝ :=
  Real.sqrt 2 ^ (α₁ + α₂) / Real.cos (π * (α₁ + α₂) / 2)

lemma segConst_nonneg {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hN : α₁ + α₂ < 1) :
    0 ≤ segConst α₁ α₂ := by
  have hcos : 0 < Real.cos (π * (α₁ + α₂) / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  unfold segConst
  positivity

/-- The `M⁺_N`-mass of the Euler kernel, in normalised form. -/
theorem integral_betaProbability_weight_le {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hN : α₁ + α₂ < 1) (s t : ℝ) :
    ∫ u, weight (α₁ + α₂) (s + u * (t - s)) ∂(betaProbability α₁ α₂)
      ≤ segConst α₁ α₂ * (weight α₁ s * weight α₂ t) := by
  have hB : (0 : ℝ) < eulerBeta α₂ α₁ := eulerBeta_pos h₂ h₁
  have hcos : 0 < Real.cos (π * (α₁ + α₂) / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  rw [integral_betaProbability]
  have hcong : ∀ u ∈ Ioo (0 : ℝ) 1,
      ((eulerBeta α₂ α₁)⁻¹ * betaDensity α₂ α₁ u) • weight (α₁ + α₂) (s + u * (t - s))
        = (eulerBeta α₂ α₁)⁻¹ *
            (betaDensity α₂ α₁ u * weight (α₁ + α₂) (s + u * (t - s))) := by
    intro u _
    rw [smul_eq_mul, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioo hcong, integral_const_mul]
  have hmain := segment_weight_bound h₁ h₂ hN s t
  have hstep : (eulerBeta α₂ α₁)⁻¹ *
      ∫ u in Ioo (0 : ℝ) 1, betaDensity α₂ α₁ u * weight (α₁ + α₂) (s + u * (t - s))
      ≤ (eulerBeta α₂ α₁)⁻¹ *
          (eulerBeta α₂ α₁ * Real.sqrt 2 ^ (α₁ + α₂) / Real.cos (π * (α₁ + α₂) / 2) *
            (weight α₁ s * weight α₂ t)) :=
    mul_le_mul_of_nonneg_left hmain (by positivity)
  refine hstep.trans (le_of_eq ?_)
  unfold segConst
  field_simp

/-- The segment map `((s, t), u) ↦ s + u (t - s)`. -/
def segMap (p : (ℝ × ℝ) × ℝ) : ℝ := p.1.1 + p.2 * (p.1.2 - p.1.1)

lemma continuous_segMap : Continuous segMap := by
  unfold segMap
  fun_prop

/-- **The representing measure**: the push-forward of `μ₁ ⊗ μ₂ ⊗ ρ_{α₁,α₂}` under the segment
map `((s,t),u) ↦ s + u (t - s)`.  In the variable `τ = s + u (t-s)` the inner factor is the Euler
kernel `eulerKernel α₁ α₂ s t` of `BetaKernel`. -/
noncomputable def segmentMeasure (α₁ α₂ : ℝ) (μ₁ μ₂ : Measure ℝ) : Measure ℝ :=
  ((μ₁.prod μ₂).prod (betaProbability α₁ α₂)).map segMap

lemma integrable_weight_comp_segMap_betaProbability {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (x : ℝ × ℝ) :
    Integrable (fun u : ℝ => weight (α₁ + α₂) (segMap (x, u))) (betaProbability α₁ α₂) := by
  have := isFiniteMeasure_betaProbability h₁ h₂
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (((continuous_weight (α₁ + α₂)).comp (continuous_segMap.comp
      (by fun_prop : Continuous fun u : ℝ => (x, u)))).aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (weight_nonneg _ _)]
  exact weight_le_one (by linarith) _

/-- **The `M⁺_{α₁+α₂}` mass bound for the representing measure.** -/
theorem memM_segmentMeasure {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hN : α₁ + α₂ < 1)
    (μ₁ μ₂ : Measure ℝ) (hm₁ : MemM α₁ μ₁) (hm₂ : MemM α₂ μ₂) :
    MemM (α₁ + α₂) (segmentMeasure α₁ α₂ μ₁ μ₂) := by
  have := sigmaFinite_of_memM h₁.le hm₁
  have := sigmaFinite_of_memM h₂.le hm₂
  have := isFiniteMeasure_betaProbability h₁ h₂
  have hmeas : Measurable fun τ : ℝ => ENNReal.ofReal (weight (α₁ + α₂) τ) :=
    (continuous_weight _).measurable.ennreal_ofReal
  have hC : 0 ≤ segConst α₁ α₂ := segConst_nonneg h₁ h₂ hN
  have hfin₁ : ∫⁻ s, ENNReal.ofReal (weight α₁ s) ∂μ₁ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (weight_nonneg α₁))).1 hm₁.2
  have hfin₂ : ∫⁻ t, ENNReal.ofReal (weight α₂ t) ∂μ₂ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (weight_nonneg α₂))).1 hm₂.2
  refine ⟨(continuous_weight _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (weight_nonneg (α₁ + α₂)))]
  have hinner : ∀ x : ℝ × ℝ,
      ∫⁻ u, ENNReal.ofReal (weight (α₁ + α₂) (segMap (x, u))) ∂(betaProbability α₁ α₂)
        ≤ ENNReal.ofReal (segConst α₁ α₂ * (weight α₁ x.1 * weight α₂ x.2)) := by
    intro x
    have hint := integrable_weight_comp_segMap_betaProbability h₁ h₂ x
    have heq := (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun u => weight_nonneg _ (segMap (x, u)))).symm
    rw [heq]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [segMap] using integral_betaProbability_weight_le h₁ h₂ hN x.1 x.2
  calc ∫⁻ τ, ENNReal.ofReal (weight (α₁ + α₂) τ) ∂(segmentMeasure α₁ α₂ μ₁ μ₂)
      = ∫⁻ p, ENNReal.ofReal (weight (α₁ + α₂) (segMap p))
          ∂((μ₁.prod μ₂).prod (betaProbability α₁ α₂)) := by
        rw [segmentMeasure, lintegral_map hmeas continuous_segMap.measurable]
    _ = ∫⁻ x, ∫⁻ u, ENNReal.ofReal (weight (α₁ + α₂) (segMap (x, u)))
          ∂(betaProbability α₁ α₂) ∂(μ₁.prod μ₂) :=
        lintegral_prod _ (hmeas.comp continuous_segMap.measurable).aemeasurable
    _ ≤ ∫⁻ x, ENNReal.ofReal (segConst α₁ α₂ * (weight α₁ x.1 * weight α₂ x.2))
          ∂(μ₁.prod μ₂) := lintegral_mono hinner
    _ = ∫⁻ x, ENNReal.ofReal (segConst α₁ α₂) *
          (ENNReal.ofReal (weight α₁ x.1) * ENNReal.ofReal (weight α₂ x.2)) ∂(μ₁.prod μ₂) := by
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (weight_nonneg _ _)]
    _ = ENNReal.ofReal (segConst α₁ α₂) *
          ∫⁻ x, ENNReal.ofReal (weight α₁ x.1) * ENNReal.ofReal (weight α₂ x.2)
            ∂(μ₁.prod μ₂) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (segConst α₁ α₂) *
          ((∫⁻ s, ENNReal.ofReal (weight α₁ s) ∂μ₁) *
            ∫⁻ t, ENNReal.ofReal (weight α₂ t) ∂μ₂) := by
        rw [lintegral_prod_mul ((continuous_weight α₁).measurable.ennreal_ofReal).aemeasurable
          ((continuous_weight α₂).measurable.ennreal_ofReal).aemeasurable]
    _ < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hfin₁ hfin₂)

/-! ## The Euler identity against the Beta probability measure -/

theorem integral_betaProbability_cpow {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (s t : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    ∫ u, (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ) ∂(betaProbability α₁ α₂)
      = (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ) * (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ) := by
  have hB : (0 : ℝ) < eulerBeta α₂ α₁ := eulerBeta_pos h₂ h₁
  have hBne : (eulerBeta α₂ α₁ : ℂ) ≠ 0 := by
    simpa using hB.ne'
  rw [integral_betaProbability]
  have hcong : ∀ u ∈ Ioo (0 : ℝ) 1,
      ((eulerBeta α₂ α₁)⁻¹ * betaDensity α₂ α₁ u) •
          (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
        = (eulerBeta α₂ α₁ : ℂ)⁻¹ * ((betaDensity α₂ α₁ u : ℂ) *
            (z - ((s + u * (t - s) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) := by
    intro u _
    rw [Complex.real_smul]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcong, integral_const_mul,
    integral_betaDensity_segment_of_im_ne_zero h₁ h₂ s t hz,
    show (eulerBeta α₂ α₁ : ℂ)⁻¹ * ((eulerBeta α₂ α₁ : ℂ) *
          (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ) * (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ))
        = ((eulerBeta α₂ α₁ : ℂ)⁻¹ * (eulerBeta α₂ α₁ : ℂ)) *
            ((z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ) * (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ)) from by ring,
    inv_mul_cancel₀ hBne, one_mul]

/-! ## The main theorem -/

lemma integrable_weight_comp_segMap {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hN : α₁ + α₂ < 1)
    {μ₁ μ₂ : Measure ℝ} [SigmaFinite μ₁] [SigmaFinite μ₂] (hm₁ : MemM α₁ μ₁)
    (hm₂ : MemM α₂ μ₂) :
    Integrable (fun p : (ℝ × ℝ) × ℝ => weight (α₁ + α₂) (segMap p))
      ((μ₁.prod μ₂).prod (betaProbability α₁ α₂)) := by
  have := isFiniteMeasure_betaProbability h₁ h₂
  have hmeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => weight (α₁ + α₂) (segMap p))
      ((μ₁.prod μ₂).prod (betaProbability α₁ α₂)) :=
    ((continuous_weight _).comp continuous_segMap).aestronglyMeasurable
  refine (integrable_prod_iff hmeas).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
  · exact integrable_weight_comp_segMap_betaProbability h₁ h₂ x
  · refine Integrable.mono' ((hm₁.mul_prod hm₂).const_mul (segConst α₁ α₂)) ?_
      (Eventually.of_forall fun x => ?_)
    · exact hmeas.norm.integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hco : ∀ u : ℝ, ‖weight (α₁ + α₂) (segMap (x, u))‖
          = weight (α₁ + α₂) (segMap (x, u)) := fun u =>
        Real.norm_of_nonneg (weight_nonneg _ _)
      simp only [hco]
      simpa [segMap] using integral_betaProbability_weight_le h₁ h₂ hN x.1 x.2

lemma integrable_cpow_comp_segMap {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hN : α₁ + α₂ < 1)
    {μ₁ μ₂ : Measure ℝ} [SigmaFinite μ₁] [SigmaFinite μ₂] (hm₁ : MemM α₁ μ₁)
    (hm₂ : MemM α₂ μ₂) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun p : (ℝ × ℝ) × ℝ =>
        (z - ((segMap p : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ))
      ((μ₁.prod μ₂).prod (betaProbability α₁ α₂)) := by
  refine Integrable.mono'
    ((integrable_weight_comp_segMap h₁ h₂ hN hm₁ hm₂).const_mul (kappa z ^ (α₁ + α₂)))
    (((continuous_cpow_sub hz _).comp continuous_segMap).aestronglyMeasurable)
    (Eventually.of_forall fun p => ?_)
  exact norm_cpow_sub_le (by linarith) hz (segMap p)

/-- **Positivity of the product of two generalised Cauchy–Stieltjes transforms below the
critical line.**  Let `α₁, α₂ > 0` with `α₁ + α₂ < 1`.  Then for **every** pair of positive Borel
measures `μ₁, μ₂` on `ℝ` with `∫ (1+|s|)^{-α₁} dμ₁ < ∞` and `∫ (1+|t|)^{-α₂} dμ₂ < ∞` — i.e. for
every `μ₁ ∈ M⁺_{α₁}(ℝ)` and `μ₂ ∈ M⁺_{α₂}(ℝ)`, with no finiteness, support or
absolute-continuity restriction — there is a positive Borel measure `ν ∈ M⁺_{α₁+α₂}(ℝ)` with
`C_{α₁}[μ₁](z) C_{α₂}[μ₂](z) = C_{α₁+α₂}[ν](z)` for every `z` off the real axis, all three
integrals being absolutely convergent.  One may take `ν = segmentMeasure α₁ α₂ μ₁ μ₂`. -/
theorem exists_memM_cauchyStieltjes_mul_eq_of_sum_lt_one {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hN : α₁ + α₂ < 1) :
    ∀ μ₁ μ₂ : Measure ℝ, MemM α₁ μ₁ → MemM α₂ μ₂ →
      ∃ ν : Measure ℝ, MemM (α₁ + α₂) ν ∧
        ∀ z : ℂ, z.im ≠ 0 →
          Integrable (fun τ : ℝ => (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) ν ∧
            cauchyStieltjes α₁ μ₁ z * cauchyStieltjes α₂ μ₂ z
              = cauchyStieltjes (α₁ + α₂) ν z := by
  intro μ₁ μ₂ hm₁ hm₂
  have := sigmaFinite_of_memM h₁.le hm₁
  have := sigmaFinite_of_memM h₂.le hm₂
  have := isFiniteMeasure_betaProbability h₁ h₂
  refine ⟨segmentMeasure α₁ α₂ μ₁ μ₂, memM_segmentMeasure h₁ h₂ hN μ₁ μ₂ hm₁ hm₂,
    fun z hz => ⟨?_, ?_⟩⟩
  · exact integrable_cpow_sub (by linarith) (memM_segmentMeasure h₁ h₂ hN μ₁ μ₂ hm₁ hm₂) hz
  · have hG := integrable_cpow_comp_segMap h₁ h₂ hN hm₁ hm₂ hz
    have hmap : cauchyStieltjes (α₁ + α₂) (segmentMeasure α₁ α₂ μ₁ μ₂) z
        = ∫ p, (z - ((segMap p : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
            ∂((μ₁.prod μ₂).prod (betaProbability α₁ α₂)) := by
      rw [cauchyStieltjes, segmentMeasure,
        integral_map continuous_segMap.measurable.aemeasurable
          (continuous_cpow_sub hz _).aestronglyMeasurable]
    have hprod : ∫ p, (z - ((segMap p : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
          ∂((μ₁.prod μ₂).prod (betaProbability α₁ α₂))
        = ∫ x, ∫ u, (z - ((segMap (x, u) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
            ∂(betaProbability α₁ α₂) ∂(μ₁.prod μ₂) := integral_prod _ hG
    have hinner : ∀ x : ℝ × ℝ,
        ∫ u, (z - ((segMap (x, u) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
            ∂(betaProbability α₁ α₂)
          = (z - (x.1 : ℂ)) ^ ((-α₁ : ℝ) : ℂ) * (z - (x.2 : ℂ)) ^ ((-α₂ : ℝ) : ℂ) := by
      intro x
      simpa [segMap] using integral_betaProbability_cpow h₁ h₂ x.1 x.2 hz
    rw [hmap, hprod]
    simp only [hinner]
    rw [integral_prod_mul (fun s : ℝ => (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ))
      (fun t : ℝ => (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ))]
    rfl

end CauchyStieltjesUniversalPairs.PositivityBelowOne
