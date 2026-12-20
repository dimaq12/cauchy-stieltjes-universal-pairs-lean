/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.SignClassification

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The Euler–Beta kernel identities at real orders

For the power-law test of `SignClassification` one needs the two Euler-type Beta integrals that
evaluate a generalised Cauchy–Stieltjes transform of a homogeneous density on a half line.  With
principal branches and `z` in the open upper half plane they read

```
∫_{-∞}^0 |s|^{a-1} (z - s)^{-α₁} ds = B(a, α₁ - a) · z^{a-α₁},
∫_0^∞     t^{b-1} (z - t)^{-α₂} dt = B(b, α₂ - b) · e^{-iπb} · z^{b-α₂},
```

for `0 < a < α₁` and `0 < b < α₂`.  Note carefully that the phase factor `e^{-iπb}` sits on the
integral over the *positive* half line and not on the one over the negative half line: for `z` in
the upper half plane and `σ > 0` the point `z + σ` is again in the upper half plane, so the first
integral is a genuine Euler integral with no branch crossing, whereas in the second one
`arg (z - t) = arg (t - z) + π`, which produces the phase.

Everything is reduced to the master identity

```
∫_0^∞ σ^{a-1} (w + σ)^{-(a+b)} dσ = B(a,b) · w^{-b},    w ∈ ℂ ∖ (-∞, 0],
```

(`integral_Ioi_cpow_mul_add_cpow_ab`), proved here by the substitution `σ = y u / (1-u)`, which
turns the half line into `(0,1)` and the integrand into the Beta density, followed by analytic
continuation in `w` from the positive real axis to the slit plane.

`B(a,b)` is the Euler Beta integral `eulerBeta a b = ∫₀¹ u^{a-1}(1-u)^{b-1} du`, identified with
`Γ(a)Γ(b)/Γ(a+b)` in `eulerBeta_eq_gamma_div`.
-/

namespace CauchyStieltjesUniversalPairs.BetaKernel

open Real MeasureTheory Set Filter Topology

/-! ## The Euler Beta integral -/

/-- The Beta density `u^{a-1}(1-u)^{b-1}` on `(0,1)`. -/
noncomputable def betaDensity (a b u : ℝ) : ℝ := u ^ (a - 1) * (1 - u) ^ (b - 1)

/-- The Euler Beta integral `B(a,b) = ∫₀¹ u^{a-1}(1-u)^{b-1} du`. -/
noncomputable def eulerBeta (a b : ℝ) : ℝ := ∫ u in Ioo (0 : ℝ) 1, betaDensity a b u

lemma betaDensity_nonneg {a b u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ betaDensity a b u :=
  mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (by linarith [hu.2]) _)

/-- The Beta density is integrable on `(0,1)` for positive parameters. -/
lemma integrableOn_betaDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (betaDensity a b) (Ioo (0 : ℝ) 1) := by
  have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa using ha)
    (by simpa using hb)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hc
  have hc' := (hc.mono_set Ioo_subset_Ioc_self).norm
  refine Integrable.congr hc' ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
  have hu0 : (0 : ℝ) ≤ u := hu.1.le
  have hu1 : (0 : ℝ) ≤ 1 - u := by linarith [hu.2]
  have e1 : (u : ℂ) ^ ((a : ℂ) - 1) = ((u ^ (a - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hu0]; push_cast; rfl
  have e2 : (1 - (u : ℂ)) ^ ((b : ℂ) - 1) = (((1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hu1]; push_cast; rfl
  simp only [betaDensity]
  rw [e1, e2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hu0 _) (Real.rpow_nonneg hu1 _))]

lemma eulerBeta_nonneg (a b : ℝ) : 0 ≤ eulerBeta a b :=
  setIntegral_nonneg measurableSet_Ioo fun _ hu => betaDensity_nonneg hu

/-- `B(a,b) = Γ(a) Γ(b) / Γ(a+b)` for positive parameters. -/
theorem eulerBeta_eq_gamma_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    eulerBeta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hbi : Complex.betaIntegral (a : ℂ) (b : ℂ) = ((eulerBeta a b : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, eulerBeta, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : (0 : ℝ) ≤ u := hu.1.le
    have hu1 : (0 : ℝ) ≤ 1 - u := by linarith [hu.2]
    have e1 : (u : ℂ) ^ ((a : ℂ) - 1) = ((u ^ (a - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hu0]; push_cast; rfl
    have e2 : (1 - (u : ℂ)) ^ ((b : ℂ) - 1) = (((1 - u) ^ (b - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hu1]; push_cast; rfl
    rw [e1, e2, ← Complex.ofReal_mul]
    rfl
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  rw [hbi] at hG
  have hGab : Complex.Gamma ((a : ℂ) + (b : ℂ)) = ((Real.Gamma (a + b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, hGab, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_inj] at hG
  have hne : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp
  linarith [hG]

/-- The Euler Beta integral is symmetric in its two parameters. -/
theorem eulerBeta_comm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : eulerBeta a b = eulerBeta b a := by
  rw [eulerBeta_eq_gamma_div ha hb, eulerBeta_eq_gamma_div hb ha, add_comm a b]
  ring

/-- The Euler Beta integral is strictly positive for positive parameters. -/
theorem eulerBeta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < eulerBeta a b := by
  rw [eulerBeta_eq_gamma_div ha hb]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (by linarith))

/-! ## Two elementary complex-power lemmas -/

/-- `‖w ^ β‖ = ‖w‖ ^ β` for a real exponent and `w ≠ 0`. -/
lemma norm_cpow_ofReal {w : ℂ} (hw : w ≠ 0) (β : ℝ) : ‖w ^ ((β : ℝ) : ℂ)‖ = ‖w‖ ^ β := by
  rw [Complex.norm_cpow_of_ne_zero hw]
  simp

/-- `(r w)^c = r^c w^c` for a positive real factor `r`. -/
lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {ζ : ℂ} (hζ : ζ ≠ 0) (c : ℂ) :
    ((r : ℂ) * ζ) ^ c = ((r : ℂ)) ^ c * ζ ^ c := by
  have hr0 : ((r : ℂ)) ≠ 0 := by simpa using hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hζ), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hζ, ← Complex.exp_add, ← add_mul,
    Complex.log_ofReal_mul hr hζ, Complex.ofReal_log hr.le]

/-- **Branch flip across the real axis.**  For `ζ` in the open upper half plane,
`ζ^c = e^{iπc} (-ζ)^c` with principal branches.  This is the source of the phase factor in the
integral over the positive half line. -/
theorem cpow_eq_exp_mul_neg_cpow {ζ : ℂ} (hζ : 0 < ζ.im) (c : ℂ) :
    ζ ^ c = Complex.exp ((π : ℂ) * Complex.I * c) * (-ζ) ^ c := by
  have h0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  have h0' : -ζ ≠ 0 := neg_ne_zero.2 h0
  have hlog : Complex.log (-ζ) = Complex.log ζ - (π : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, Complex.sub_re, Complex.mul_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hζ, Complex.sub_im,
        Complex.mul_im]
  rw [Complex.cpow_def_of_ne_zero h0, Complex.cpow_def_of_ne_zero h0', hlog, ← Complex.exp_add]
  congr 1
  ring

/-- `(-ζ)^c = e^{-iπc} ζ^c` for `ζ` in the open upper half plane. -/
theorem neg_cpow_eq_exp_mul_cpow {ζ : ℂ} (hζ : 0 < ζ.im) (c : ℂ) :
    (-ζ) ^ c = Complex.exp (-((π : ℂ) * Complex.I * c)) * ζ ^ c := by
  rw [cpow_eq_exp_mul_neg_cpow hζ c, ← mul_assoc, ← Complex.exp_add]
  simp

/-! ## The segment from `1` to `w` inside the slit plane -/

/-- For `w` in the slit plane and `u ∈ [0,1]` the convex combination `u + (1-u) w` is again in
the slit plane. -/
lemma mem_slitPlane_segment {w : ℂ} (hw : w ∈ Complex.slitPlane) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : (u : ℂ) + (1 - (u : ℂ)) * w ∈ Complex.slitPlane := by
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · subst h1
    simp
  · have hu0 : (0 : ℝ) ≤ u := hu.1
    have hre : ((u : ℂ) + (1 - (u : ℂ)) * w).re = u + (1 - u) * w.re := by
      simp [Complex.add_re, Complex.mul_re]
    have him : ((u : ℂ) + (1 - (u : ℂ)) * w).im = (1 - u) * w.im := by
      simp [Complex.add_im, Complex.mul_im]
    rw [Complex.mem_slitPlane_iff] at hw ⊢
    rcases hw with hw | hw
    · left
      rw [hre]
      nlinarith
    · right
      rw [him]
      exact mul_ne_zero (by linarith) hw

/-! ## The substitution `σ = y u / (1 - u)` -/

lemma strictMonoOn_scaledMap {y : ℝ} (hy : 0 < y) :
    StrictMonoOn (fun u : ℝ => y * u / (1 - u)) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have h2 : 0 < 1 - v := by linarith [hv.2]
  simp only
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_lt_mul_of_pos_left huv hy, hu.1, hv.1]

lemma image_scaledMap {y : ℝ} (hy : 0 < y) :
    (fun u : ℝ => y * u / (1 - u)) '' (Ioo (0 : ℝ) 1) = Ioi 0 := by
  ext σ
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 : 0 < 1 - u := by linarith [hu.2]
    exact div_pos (mul_pos hy hu.1) h1
  · intro hσ
    have hσ' : 0 < σ := hσ
    have hyσ : 0 < y + σ := by linarith
    refine ⟨σ / (y + σ), ⟨div_pos hσ' hyσ, ?_⟩, ?_⟩
    · rw [div_lt_one hyσ]
      linarith
    · have hd : (1 : ℝ) - σ / (y + σ) = y / (y + σ) := by field_simp; ring
      simp only
      rw [hd]
      field_simp

lemma hasDerivAt_scaledMap (y : ℝ) {u : ℝ} (hu : u ≠ 1) :
    HasDerivAt (fun v : ℝ => y * v / (1 - v)) (y / (1 - u) ^ 2) u := by
  have h1 : (1 : ℝ) - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have hnum : HasDerivAt (fun v : ℝ => y * v) y u := by
    simpa using (hasDerivAt_id u).const_mul y
  have hden : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  refine (hnum.div hden h1).congr_deriv ?_
  field_simp
  ring

/-- Change of variables `σ = y u / (1-u)`, turning `(0, ∞)` into `(0,1)`. -/
theorem integral_Ioi_eq_integral_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ} (hy : 0 < y) (f : ℝ → E) :
    ∫ σ in Ioi (0 : ℝ), f σ
      = ∫ u in Ioo (0 : ℝ) 1, (y * (1 - u) ^ (-(2 : ℝ))) • f (y * u / (1 - u)) := by
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := fun u : ℝ => y * u / (1 - u)) (f' := fun u : ℝ => y / (1 - u) ^ 2)
    (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun u hu => (hasDerivAt_scaledMap y (ne_of_lt hu.2)).hasDerivWithinAt)
    (strictMonoOn_scaledMap hy).injOn f
  rw [image_scaledMap hy] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have hrw : |y / (1 - u) ^ 2| = y * (1 - u) ^ (-(2 : ℝ)) := by
    rw [abs_of_pos (by positivity), Real.rpow_neg h1.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [hrw]

/-! ## The Beta density behind the substitution -/

/-- The pointwise identity behind the substitution, scaled base point. -/
theorem substituted_integrand {a b y u : ℝ} (hy : 0 < y) (hu : u ∈ Ioo (0 : ℝ) 1) :
    y * (1 - u) ^ (-(2 : ℝ)) *
        ((y * u * (1 - u)⁻¹) ^ (a - 1) * (y * (1 - u)⁻¹) ^ (-(a + b)))
      = y ^ (-b) * betaDensity a b u := by
  have hu0 : 0 < u := hu.1
  have hv0 : 0 < 1 - u := by linarith [hu.2]
  have hinv : (0 : ℝ) ≤ (1 - u)⁻¹ := inv_nonneg.2 hv0.le
  have r1 : (y * u * (1 - u)⁻¹) ^ (a - 1)
      = y ^ (a - 1) * u ^ (a - 1) * (1 - u) ^ (-(a - 1)) := by
    rw [Real.mul_rpow (mul_nonneg hy.le hu0.le) hinv, Real.mul_rpow hy.le hu0.le,
      Real.inv_rpow hv0.le, ← Real.rpow_neg hv0.le]
  have r2 : (y * (1 - u)⁻¹) ^ (-(a + b)) = y ^ (-(a + b)) * (1 - u) ^ (a + b) := by
    rw [Real.mul_rpow hy.le hinv, Real.inv_rpow hv0.le, ← Real.rpow_neg hv0.le, neg_neg]
  have hY : y * (y ^ (a - 1) * y ^ (-(a + b))) = y ^ (-b) := by
    rw [← Real.rpow_add hy]
    nth_rewrite 1 [show y = y ^ (1 : ℝ) from (Real.rpow_one y).symm]
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have hV : (1 - u) ^ (-(2 : ℝ)) * ((1 - u) ^ (-(a - 1)) * (1 - u) ^ (a + b))
      = (1 - u) ^ (b - 1) := by
    rw [← Real.rpow_add hv0, ← Real.rpow_add hv0]
    congr 1
    ring
  rw [r1, r2]
  unfold betaDensity
  calc y * (1 - u) ^ (-(2 : ℝ)) *
        (y ^ (a - 1) * u ^ (a - 1) * (1 - u) ^ (-(a - 1)) * (y ^ (-(a + b)) * (1 - u) ^ (a + b)))
      = y * (y ^ (a - 1) * y ^ (-(a + b))) *
          ((1 - u) ^ (-(2 : ℝ)) * ((1 - u) ^ (-(a - 1)) * (1 - u) ^ (a + b))) * u ^ (a - 1) := by
        ring
    _ = y ^ (-b) * (1 - u) ^ (b - 1) * u ^ (a - 1) := by rw [hY, hV]
    _ = y ^ (-b) * (u ^ (a - 1) * (1 - u) ^ (b - 1)) := by ring

/-- The pointwise identity behind the substitution, unscaled base point. -/
theorem substituted_integrand_one {a b u P : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hP : 0 < P) :
    (1 - u) ^ (-(2 : ℝ)) * ((u * (1 - u)⁻¹) ^ (a - 1) * (P * (1 - u)⁻¹) ^ (-(a + b)))
      = betaDensity a b u * P ^ (-(a + b)) := by
  have hu0 : 0 < u := hu.1
  have hv0 : 0 < 1 - u := by linarith [hu.2]
  have hinv : (0 : ℝ) ≤ (1 - u)⁻¹ := inv_nonneg.2 hv0.le
  have r1 : (u * (1 - u)⁻¹) ^ (a - 1) = u ^ (a - 1) * (1 - u) ^ (-(a - 1)) := by
    rw [Real.mul_rpow hu0.le hinv, Real.inv_rpow hv0.le, ← Real.rpow_neg hv0.le]
  have r2 : (P * (1 - u)⁻¹) ^ (-(a + b)) = P ^ (-(a + b)) * (1 - u) ^ (a + b) := by
    rw [Real.mul_rpow hP.le hinv, Real.inv_rpow hv0.le, ← Real.rpow_neg hv0.le, neg_neg]
  have hV : (1 - u) ^ (-(2 : ℝ)) * ((1 - u) ^ (-(a - 1)) * (1 - u) ^ (a + b))
      = (1 - u) ^ (b - 1) := by
    rw [← Real.rpow_add hv0, ← Real.rpow_add hv0]
    congr 1
    ring
  rw [r1, r2]
  unfold betaDensity
  calc (1 - u) ^ (-(2 : ℝ)) *
        (u ^ (a - 1) * (1 - u) ^ (-(a - 1)) * (P ^ (-(a + b)) * (1 - u) ^ (a + b)))
      = ((1 - u) ^ (-(2 : ℝ)) * ((1 - u) ^ (-(a - 1)) * (1 - u) ^ (a + b))) * u ^ (a - 1) *
          P ^ (-(a + b)) := by ring
    _ = (1 - u) ^ (b - 1) * u ^ (a - 1) * P ^ (-(a + b)) := by rw [hV]
    _ = u ^ (a - 1) * (1 - u) ^ (b - 1) * P ^ (-(a + b)) := by ring

/-! ## The real master identity -/

/-- **Euler's integral on the half line, real base point.**  For `a, b, y > 0`,
`∫₀^∞ σ^{a-1} (y + σ)^{-(a+b)} dσ = B(a,b) y^{-b}`. -/
theorem integral_Ioi_rpow_mul_add_rpow (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ σ in Ioi (0 : ℝ), σ ^ (a - 1) * (y + σ) ^ (-(a + b)) = eulerBeta a b * y ^ (-b) := by
  rw [integral_Ioi_eq_integral_Ioo hy (fun σ : ℝ => σ ^ (a - 1) * (y + σ) ^ (-(a + b)))]
  have hcong : ∀ u ∈ Ioo (0 : ℝ) 1,
      (y * (1 - u) ^ (-(2 : ℝ))) • ((y * u / (1 - u)) ^ (a - 1) *
          (y + y * u / (1 - u)) ^ (-(a + b))) = y ^ (-b) * betaDensity a b u := by
    intro u hu
    have hv0 : 0 < 1 - u := by linarith [hu.2]
    rw [smul_eq_mul, show y * u / (1 - u) = y * u * (1 - u)⁻¹ by ring,
      show y + y * u * (1 - u)⁻¹ = y * (1 - u)⁻¹ by field_simp; ring]
    exact substituted_integrand hy hu
  rw [setIntegral_congr_fun measurableSet_Ioo hcong, integral_const_mul, ← eulerBeta]
  ring

/-- The same integral written as a Beta superposition over `(0,1)`. -/
theorem integral_Ioo_betaDensity_mul_segment (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ u in Ioo (0 : ℝ) 1, betaDensity a b u * (u + (1 - u) * y) ^ (-(a + b))
      = eulerBeta a b * y ^ (-b) := by
  rw [← integral_Ioi_rpow_mul_add_rpow a b hy,
    integral_Ioi_eq_integral_Ioo (y := 1) one_pos
      (fun σ : ℝ => σ ^ (a - 1) * (y + σ) ^ (-(a + b)))]
  refine (setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_).symm
  have hu0 : 0 < u := hu.1
  have hv0 : 0 < 1 - u := by linarith [hu.2]
  have hP : 0 < u + (1 - u) * y := by positivity
  rw [smul_eq_mul, one_mul, show (1 : ℝ) * u / (1 - u) = u * (1 - u)⁻¹ by ring,
    show y + u * (1 - u)⁻¹ = (u + (1 - u) * y) * (1 - u)⁻¹ by field_simp; ring]
  exact substituted_integrand_one hu hP

/-! ## The kernel integral and its analytic continuation -/

/-- The Beta superposition `∫₀¹ u^{a-1}(1-u)^{b-1} (u + (1-u) w)^{-(a+b)} du`. -/
noncomputable def kernelIntegral (a b : ℝ) (w : ℂ) : ℂ :=
  ∫ u in Ioo (0 : ℝ) 1,
    (betaDensity a b u : ℂ) * ((u : ℂ) + (1 - (u : ℂ)) * w) ^ ((-(a + b) : ℝ) : ℂ)

/-- The continuation target `B(a,b) w^{-b}`. -/
noncomputable def kernelTarget (a b : ℝ) (w : ℂ) : ℂ :=
  (eulerBeta a b : ℂ) * w ^ ((-b : ℝ) : ℂ)

lemma measurable_kernelIntegrand (a b : ℝ) (w : ℂ) :
    Measurable (fun u : ℝ =>
      (betaDensity a b u : ℂ) * ((u : ℂ) + (1 - (u : ℂ)) * w) ^ ((-(a + b) : ℝ) : ℂ)) := by
  unfold betaDensity
  fun_prop

/-- Differentiability of the kernel integral in the parameter, on the slit plane. -/
theorem differentiableAt_kernelIntegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Complex.slitPlane) : DifferentiableAt ℂ (kernelIntegral a b) w₀ := by
  have hα : 0 < a + b := by linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Complex.isOpen_slitPlane w₀ hw₀
  have hcb : Metric.closedBall w₀ (ε / 2) ⊆ Complex.slitPlane :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  set K : Set (ℂ × ℝ) := Metric.closedBall w₀ (ε / 2) ×ˢ Icc (0 : ℝ) 1 with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨(w₀, 0), Metric.mem_closedBall_self (by linarith), by norm_num⟩
  have hgc : ContinuousOn (fun p : ℂ × ℝ => ‖(p.2 : ℂ) + (1 - (p.2 : ℂ)) * p.1‖) K := by
    fun_prop
  obtain ⟨p₀, hp₀K, hp₀⟩ := hKc.exists_isMinOn hKne hgc
  set δ := ‖(p₀.2 : ℂ) + (1 - (p₀.2 : ℂ)) * p₀.1‖ with hδdef
  have hδ : 0 < δ :=
    norm_pos_iff.2 (Complex.slitPlane_ne_zero (mem_slitPlane_segment (hcb hp₀K.1) hp₀K.2))
  have hlow : ∀ w ∈ Metric.closedBall w₀ (ε / 2), ∀ u ∈ Ioo (0 : ℝ) 1,
      δ ≤ ‖(u : ℂ) + (1 - (u : ℂ)) * w‖ := fun w hw u hu =>
    isMinOn_iff.1 hp₀ (w, u) ⟨hw, ⟨hu.1.le, hu.2.le⟩⟩
  have hslit : ∀ w ∈ Metric.closedBall w₀ (ε / 2), ∀ u ∈ Ioo (0 : ℝ) 1,
      (u : ℂ) + (1 - (u : ℂ)) * w ∈ Complex.slitPlane := fun w hw u hu =>
    mem_slitPlane_segment (hcb hw) ⟨hu.1.le, hu.2.le⟩
  set F : ℂ → ℝ → ℂ := fun w u =>
    (betaDensity a b u : ℂ) * ((u : ℂ) + (1 - (u : ℂ)) * w) ^ ((-(a + b) : ℝ) : ℂ) with hFdef
  set F' : ℂ → ℝ → ℂ := fun w u => (betaDensity a b u : ℂ) *
    ((((-(a + b) : ℝ) : ℂ)) * ((u : ℂ) + (1 - (u : ℂ)) * w) ^ ((((-(a + b) : ℝ) : ℂ)) - 1) *
      (1 - (u : ℂ))) with hF'def
  have hWint : IntegrableOn (betaDensity a b) (Ioo (0 : ℝ) 1) := integrableOn_betaDensity ha hb
  have hmeasF : ∀ w : ℂ, AEStronglyMeasurable (F w) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun w => (measurable_kernelIntegrand a b w).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    apply Measurable.aestronglyMeasurable
    simp only [hF'def, betaDensity]
    fun_prop
  have hw₀mem : w₀ ∈ Metric.closedBall w₀ (ε / 2) := Metric.mem_closedBall_self (by linarith)
  have hFint : Integrable (F w₀) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.mono' (hWint.mul_const (δ ^ (-(a + b)))) (hmeasF w₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp only [hFdef]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaDensity_nonneg hu),
      norm_cpow_ofReal (Complex.slitPlane_ne_zero (hslit w₀ hw₀mem u hu))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hδ (hlow w₀ hw₀mem u hu) (by linarith))
      (betaDensity_nonneg hu)
  have hbound : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ w ∈ Metric.ball w₀ (ε / 2),
      ‖F' w u‖ ≤ betaDensity a b u * ((a + b) * δ ^ (-(a + b) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro w hw
    have hw' := Metric.ball_subset_closedBall hw
    have h1 : ‖((u : ℂ) + (1 - (u : ℂ)) * w) ^ ((((-(a + b) : ℝ) : ℂ)) - 1)‖
        ≤ δ ^ (-(a + b) - 1) := by
      rw [show (((-(a + b) : ℝ) : ℂ)) - 1 = ((-(a + b) - 1 : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_ofReal (Complex.slitPlane_ne_zero (hslit w hw' u hu))]
      exact Real.rpow_le_rpow_of_nonpos hδ (hlow w hw' u hu) (by linarith)
    have h2 : ‖(1 : ℂ) - (u : ℂ)‖ ≤ 1 := by
      rw [show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.2])]
      linarith [hu.1]
    have h3 : ‖((((-(a + b) : ℝ) : ℂ)))‖ = a + b := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hα]
    have h4 : (0 : ℝ) ≤ ‖((u : ℂ) + (1 - (u : ℂ)) * w) ^ ((((-(a + b) : ℝ) : ℂ)) - 1)‖ :=
      norm_nonneg _
    calc ‖F' w u‖
        = betaDensity a b u * ((a + b) *
            ‖((u : ℂ) + (1 - (u : ℂ)) * w) ^ ((((-(a + b) : ℝ) : ℂ)) - 1)‖ *
            ‖(1 : ℂ) - (u : ℂ)‖) := by
          simp only [hF'def, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (betaDensity_nonneg hu), h3]
      _ ≤ betaDensity a b u * ((a + b) * δ ^ (-(a + b) - 1) * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hu)
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hα.le) h2 (norm_nonneg _) ?_
          exact mul_nonneg hα.le (Real.rpow_nonneg hδ.le _)
      _ = betaDensity a b u * ((a + b) * δ ^ (-(a + b) - 1)) := by ring
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ w ∈ Metric.ball w₀ (ε / 2),
      HasDerivAt (fun w => F w u) (F' w u) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro w hw
    have hw' := Metric.ball_subset_closedBall hw
    have hbase : HasDerivAt (fun w : ℂ => (u : ℂ) + (1 - (u : ℂ)) * w) (1 - (u : ℂ)) w := by
      simpa using ((hasDerivAt_id w).const_mul (1 - (u : ℂ))).const_add (u : ℂ)
    have h2 := (hbase.cpow_const (c := ((-(a + b) : ℝ) : ℂ)) (hslit w hw' u hu)).const_mul
      (betaDensity a b u : ℂ)
    simpa [hFdef, hF'def, mul_assoc] using h2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ (by linarith : (0 : ℝ) < ε / 2))
    (Eventually.of_forall hmeasF) hFint hmeasF' hbound (hWint.mul_const _) hdiff
  exact key.2.differentiableAt

/-- The kernel integral at a positive real parameter. -/
theorem kernelIntegral_ofReal (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    kernelIntegral a b ((y : ℝ) : ℂ) = kernelTarget a b ((y : ℝ) : ℂ) := by
  have hI : kernelIntegral a b ((y : ℝ) : ℂ)
      = ∫ u in Ioo (0 : ℝ) 1,
          (((betaDensity a b u * (u + (1 - u) * y) ^ (-(a + b)) : ℝ)) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := hu.1
    have hv0 : 0 < 1 - u := by linarith [hu.2]
    have hP : 0 < u + (1 - u) * y := by positivity
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hP.le]
    congr 2
    push_cast
    ring
  rw [hI, integral_complex_ofReal, integral_Ioo_betaDensity_mul_segment a b hy,
    kernelTarget, ← Complex.ofReal_cpow hy.le, ← Complex.ofReal_mul]

/-- **The master identity after analytic continuation.** -/
theorem kernelIntegral_eq_kernelTarget {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) : kernelIntegral a b w = kernelTarget a b w := by
  have hU := Complex.isOpen_slitPlane
  have hΦ : AnalyticOnNhd ℂ (kernelIntegral a b) Complex.slitPlane :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_kernelIntegral ha hb hz).differentiableWithinAt) hU
  have hΨ : AnalyticOnNhd ℂ (kernelTarget a b) Complex.slitPlane := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    have h := ((Complex.hasStrictDerivAt_cpow_const (x := z) (c := ((-b : ℝ) : ℂ))
      hz).hasDerivAt.const_mul (eulerBeta a b : ℂ)).differentiableAt
    exact h.differentiableWithinAt
  have hpre : IsPreconnected Complex.slitPlane :=
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), kernelIntegral a b z = kernelTarget a b z := by
    have hlim : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (1 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hcomp := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h0
        simpa [Function.comp_def] using hcomp
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        intro hcon
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, Complex.ofReal_inj] at hcon
        linarith
    refine hlim.frequently (Frequently.of_forall fun n => ?_)
    have hy : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    exact kernelIntegral_ofReal a b hy
  exact hΦ.eqOn_of_preconnected_of_frequently_eq hΨ hpre Complex.one_mem_slitPlane hfreq hw

/-! ## The master Euler identity for complex base points -/

/-- The pointwise identity behind the complex substitution. -/
theorem substituted_integrand_complex {a b u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    ((1 : ℝ) * (1 - u) ^ (-(2 : ℝ))) •
        ((((1 : ℝ) * u / (1 - u) : ℝ) : ℂ) ^ ((a - 1 : ℝ) : ℂ) *
          (w + (((1 : ℝ) * u / (1 - u) : ℝ) : ℂ)) ^ ((-(a + b) : ℝ) : ℂ))
      = (betaDensity a b u : ℂ) * ((u : ℂ) + (1 - (u : ℂ)) * w) ^ ((-(a + b) : ℝ) : ℂ) := by
  have hu0 : 0 < u := hu.1
  have hv0 : 0 < 1 - u := by linarith [hu.2]
  have hinv : (0 : ℝ) < (1 - u)⁻¹ := inv_pos.2 hv0
  have hζ0 : ((u : ℂ) + (1 - (u : ℂ)) * w) ≠ 0 :=
    Complex.slitPlane_ne_zero (mem_slitPlane_segment hw ⟨hu0.le, hu.2.le⟩)
  have hscalar : (1 - u) ^ (-(2 : ℝ)) *
      ((u * (1 - u)⁻¹) ^ (a - 1) * (1 - u)⁻¹ ^ (-(a + b))) = betaDensity a b u := by
    have h := substituted_integrand_one (a := a) (b := b) (P := 1) hu one_pos
    rw [one_mul, Real.one_rpow, mul_one] at h
    exact h
  have e0 : (1 : ℝ) * u / (1 - u) = u * (1 - u)⁻¹ := by ring
  have e2 : w + ((u * (1 - u)⁻¹ : ℝ) : ℂ)
      = (((1 - u)⁻¹ : ℝ) : ℂ) * ((u : ℂ) + (1 - (u : ℂ)) * w) := by
    have hc : ((1 : ℂ) - (u : ℂ)) ≠ 0 := by
      rw [show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.2 hv0.ne'
    push_cast
    field_simp
    ring
  rw [e0, e2, ofReal_mul_cpow hinv hζ0,
    ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ u * (1 - u)⁻¹),
    ← Complex.ofReal_cpow hinv.le, Complex.real_smul]
  rw [show (((1 : ℝ) * (1 - u) ^ (-(2 : ℝ)) : ℝ) : ℂ) *
        ((((u * (1 - u)⁻¹) ^ (a - 1) : ℝ) : ℂ) *
          ((((1 - u)⁻¹ ^ (-(a + b)) : ℝ) : ℂ) *
            ((u : ℂ) + (1 - (u : ℂ)) * w) ^ ((-(a + b) : ℝ) : ℂ)))
      = ((((1 - u) ^ (-(2 : ℝ)) *
            ((u * (1 - u)⁻¹) ^ (a - 1) * (1 - u)⁻¹ ^ (-(a + b))) : ℝ)) : ℂ) *
          ((u : ℂ) + (1 - (u : ℂ)) * w) ^ ((-(a + b) : ℝ) : ℂ) from by push_cast; ring,
    hscalar]

/-- **Euler's integral on the half line, complex base point.**  For `a, b > 0` and `w` off the
cut `(-∞, 0]`, `∫₀^∞ σ^{a-1} (w + σ)^{-(a+b)} dσ = B(a,b) w^{-b}`. -/
theorem integral_Ioi_cpow_mul_add_cpow_ab {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    ∫ σ in Ioi (0 : ℝ), ((σ : ℂ)) ^ ((a - 1 : ℝ) : ℂ) * (w + (σ : ℂ)) ^ ((-(a + b) : ℝ) : ℂ)
      = (eulerBeta a b : ℂ) * w ^ ((-b : ℝ) : ℂ) := by
  rw [integral_Ioi_eq_integral_Ioo (y := 1) one_pos
      (fun σ : ℝ => ((σ : ℂ)) ^ ((a - 1 : ℝ) : ℂ) * (w + (σ : ℂ)) ^ ((-(a + b) : ℝ) : ℂ)),
    setIntegral_congr_fun measurableSet_Ioo
      (fun u hu => substituted_integrand_complex (a := a) (b := b) hu hw)]
  exact kernelIntegral_eq_kernelTarget ha hb hw

/-- The same identity in terms of the total order `α` and a sub-order `a`. -/
theorem integral_Ioi_cpow_mul_add_cpow {a α : ℝ} (ha : 0 < a) (haα : a < α) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    ∫ σ in Ioi (0 : ℝ), ((σ : ℂ)) ^ ((a - 1 : ℝ) : ℂ) * (w + (σ : ℂ)) ^ ((-α : ℝ) : ℂ)
      = (eulerBeta a (α - a) : ℂ) * w ^ ((a - α : ℝ) : ℂ) := by
  have hb : 0 < α - a := by linarith
  have h := integral_Ioi_cpow_mul_add_cpow_ab ha hb hw
  rw [show a + (α - a) = α from by ring, show (-(α - a) : ℝ) = a - α from by ring] at h
  exact h

/-! ## The two Euler–Beta identities on the two half lines -/

/-- **Euler–Beta identity on the negative half line, no phase factor.**  For `0 < a < α₁` and
`z` in the open upper half plane,
`∫_{-∞}^0 |s|^{a-1} (z - s)^{-α₁} ds = B(a, α₁ - a) z^{a-α₁}`. -/
theorem integral_Iio_abs_cpow_mul_sub_cpow {a α₁ : ℝ} (ha : 0 < a) (haα : a < α₁) {z : ℂ}
    (hz : 0 < z.im) :
    ∫ s in Iio (0 : ℝ), ((|s| : ℝ) : ℂ) ^ ((a - 1 : ℝ) : ℂ) * (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ)
      = (eulerBeta a (α₁ - a) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ) := by
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hz.ne')
  have hcong : ∀ s ∈ Iic (0 : ℝ),
      ((|s| : ℝ) : ℂ) ^ ((a - 1 : ℝ) : ℂ) * (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ)
        = (((-s : ℝ) : ℂ)) ^ ((a - 1 : ℝ) : ℂ) *
            (z + ((-s : ℝ) : ℂ)) ^ ((-α₁ : ℝ) : ℂ) := by
    intro s hs
    rw [abs_of_nonpos hs, show (z + ((-s : ℝ) : ℂ)) = z - (s : ℂ) by push_cast; ring]
  calc (∫ s in Iio (0 : ℝ), ((|s| : ℝ) : ℂ) ^ ((a - 1 : ℝ) : ℂ) *
          (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ))
      = ∫ s in Iic (0 : ℝ), ((|s| : ℝ) : ℂ) ^ ((a - 1 : ℝ) : ℂ) *
          (z - (s : ℂ)) ^ ((-α₁ : ℝ) : ℂ) := MeasureTheory.integral_Iic_eq_integral_Iio.symm
    _ = ∫ s in Iic (0 : ℝ), (((-s : ℝ) : ℂ)) ^ ((a - 1 : ℝ) : ℂ) *
          (z + ((-s : ℝ) : ℂ)) ^ ((-α₁ : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Iic hcong
    _ = ∫ σ in Ioi (0 : ℝ), ((σ : ℂ)) ^ ((a - 1 : ℝ) : ℂ) *
          (z + (σ : ℂ)) ^ ((-α₁ : ℝ) : ℂ) := by
        simpa using integral_comp_neg_Iic (0 : ℝ)
          (fun σ : ℝ => ((σ : ℂ)) ^ ((a - 1 : ℝ) : ℂ) * (z + (σ : ℂ)) ^ ((-α₁ : ℝ) : ℂ))
    _ = (eulerBeta a (α₁ - a) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ) :=
        integral_Ioi_cpow_mul_add_cpow ha haα hslit

/-- **Euler–Beta identity on the positive half line, with the phase factor.**  For `0 < b < α₂`
and `z` in the open upper half plane,
`∫_0^∞ t^{b-1} (z - t)^{-α₂} dt = B(b, α₂ - b) e^{-iπb} z^{b-α₂}`. -/
theorem integral_Ioi_cpow_mul_sub_cpow {b α₂ : ℝ} (hb : 0 < b) (hbα : b < α₂) {z : ℂ}
    (hz : 0 < z.im) :
    ∫ t in Ioi (0 : ℝ), ((t : ℂ)) ^ ((b - 1 : ℝ) : ℂ) * (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ)
      = (eulerBeta b (α₂ - b) : ℂ) * Complex.exp (-((π : ℂ) * (b : ℂ) * Complex.I)) *
          z ^ ((b - α₂ : ℝ) : ℂ) := by
  have hnegz : (-z) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hz.ne'))
  have hcong : ∀ t ∈ Ioi (0 : ℝ),
      ((t : ℂ)) ^ ((b - 1 : ℝ) : ℂ) * (z - (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ)
        = Complex.exp ((π : ℂ) * Complex.I * ((-α₂ : ℝ) : ℂ)) *
            (((t : ℂ)) ^ ((b - 1 : ℝ) : ℂ) * ((-z) + (t : ℂ)) ^ ((-α₂ : ℝ) : ℂ)) := by
    intro t _
    have him : 0 < (z - (t : ℂ)).im := by simpa using hz
    rw [cpow_eq_exp_mul_neg_cpow him, show -(z - (t : ℂ)) = (-z) + (t : ℂ) by ring]
    ring
  have hexp : Complex.exp ((π : ℂ) * Complex.I * ((-α₂ : ℝ) : ℂ)) *
      Complex.exp (-((π : ℂ) * Complex.I * ((b - α₂ : ℝ) : ℂ)))
      = Complex.exp (-((π : ℂ) * (b : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcong, integral_const_mul,
    integral_Ioi_cpow_mul_add_cpow hb hbα hnegz,
    neg_cpow_eq_exp_mul_cpow hz ((b - α₂ : ℝ) : ℂ)]
  rw [show Complex.exp ((π : ℂ) * Complex.I * ((-α₂ : ℝ) : ℂ)) *
        ((eulerBeta b (α₂ - b) : ℂ) *
          (Complex.exp (-((π : ℂ) * Complex.I * ((b - α₂ : ℝ) : ℂ))) *
            z ^ ((b - α₂ : ℝ) : ℂ)))
      = (eulerBeta b (α₂ - b) : ℂ) *
          (Complex.exp ((π : ℂ) * Complex.I * ((-α₂ : ℝ) : ℂ)) *
            Complex.exp (-((π : ℂ) * Complex.I * ((b - α₂ : ℝ) : ℂ)))) *
          z ^ ((b - α₂ : ℝ) : ℂ) from by ring, hexp]

/-! ## The Euler kernel on a bounded interval and its total mass -/

lemma strictMonoOn_affineMap {s t : ℝ} (hst : s < t) :
    StrictMonoOn (fun u : ℝ => s + u * (t - s)) (Ioo (0 : ℝ) 1) := by
  intro u _ v _ huv
  simp only
  nlinarith [sub_pos.2 hst]

lemma image_affineMap {s t : ℝ} (hst : s < t) :
    (fun u : ℝ => s + u * (t - s)) '' (Ioo (0 : ℝ) 1) = Ioo s t := by
  have hd : (0 : ℝ) < t - s := by linarith
  ext τ
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  · intro hτ
    refine ⟨(τ - s) / (t - s), ⟨div_pos (by linarith [hτ.1]) hd, ?_⟩, ?_⟩
    · rw [div_lt_one hd]
      linarith [hτ.2]
    · simp only
      field_simp
      ring

lemma hasDerivAt_affineMap (s t u : ℝ) :
    HasDerivAt (fun v : ℝ => s + v * (t - s)) (t - s) u := by
  simpa using ((hasDerivAt_id u).mul_const (t - s)).const_add s

/-- Change of variables `τ = s + u (t - s)`, turning `(s,t)` into `(0,1)`. -/
theorem integral_Ioo_eq_integral_Ioo_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : ℝ} (hst : s < t) (f : ℝ → E) :
    ∫ τ in Ioo s t, f τ = ∫ u in Ioo (0 : ℝ) 1, (t - s) • f (s + u * (t - s)) := by
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := fun u : ℝ => s + u * (t - s)) (f' := fun _ : ℝ => t - s) (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo (fun u _ => (hasDerivAt_affineMap s t u).hasDerivWithinAt)
    (strictMonoOn_affineMap hst).injOn f
  rw [image_affineMap hst] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [abs_of_pos (by linarith : (0 : ℝ) < t - s)]

/-- The Euler Beta integral over a bounded interval:
`∫_s^t (τ - s)^{α₂-1} (t - τ)^{α₁-1} dτ = B(α₂, α₁) (t - s)^{α₁+α₂-1}`. -/
theorem integral_Ioo_rpow_mul_rpow (α₁ α₂ : ℝ) {s t : ℝ} (hst : s < t) :
    ∫ τ in Ioo s t, (τ - s) ^ (α₂ - 1) * (t - τ) ^ (α₁ - 1)
      = eulerBeta α₂ α₁ * (t - s) ^ (α₁ + α₂ - 1) := by
  have hd : (0 : ℝ) < t - s := by linarith
  rw [integral_Ioo_eq_integral_Ioo_unit hst
    (fun τ : ℝ => (τ - s) ^ (α₂ - 1) * (t - τ) ^ (α₁ - 1))]
  have hc : (t - s) * ((t - s) ^ (α₂ - 1) * (t - s) ^ (α₁ - 1)) = (t - s) ^ (α₁ + α₂ - 1) := by
    rw [← Real.rpow_add hd]
    nth_rewrite 1 [show (t - s) = (t - s) ^ (1 : ℝ) from (Real.rpow_one _).symm]
    rw [← Real.rpow_add hd]
    congr 1
    ring
  have hcong : ∀ u ∈ Ioo (0 : ℝ) 1,
      (t - s) • ((s + u * (t - s) - s) ^ (α₂ - 1) * (t - (s + u * (t - s))) ^ (α₁ - 1))
        = (t - s) ^ (α₁ + α₂ - 1) * betaDensity α₂ α₁ u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    rw [smul_eq_mul, show s + u * (t - s) - s = u * (t - s) by ring,
      show t - (s + u * (t - s)) = (1 - u) * (t - s) by ring,
      Real.mul_rpow hu0.le hd.le, Real.mul_rpow hu1.le hd.le]
    unfold betaDensity
    calc (t - s) * (u ^ (α₂ - 1) * (t - s) ^ (α₂ - 1) *
          ((1 - u) ^ (α₁ - 1) * (t - s) ^ (α₁ - 1)))
        = (t - s) * ((t - s) ^ (α₂ - 1) * (t - s) ^ (α₁ - 1)) *
            (u ^ (α₂ - 1) * (1 - u) ^ (α₁ - 1)) := by ring
      _ = (t - s) ^ (α₁ + α₂ - 1) * (u ^ (α₂ - 1) * (1 - u) ^ (α₁ - 1)) := by rw [hc]
  rw [setIntegral_congr_fun measurableSet_Ioo hcong, integral_const_mul, ← eulerBeta]
  ring

/-- The normalised Euler kernel on `(s,t)`:
`k_{s,t}(τ) = B(α₁,α₂)^{-1} (τ-s)^{α₂-1} (t-τ)^{α₁-1} (t-s)^{1-α₁-α₂}`. -/
noncomputable def eulerKernel (α₁ α₂ s t τ : ℝ) : ℝ :=
  (eulerBeta α₁ α₂)⁻¹ * ((τ - s) ^ (α₂ - 1) * (t - τ) ^ (α₁ - 1)) * (t - s) ^ (1 - (α₁ + α₂))

lemma eulerKernel_nonneg {α₁ α₂ s t τ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hst : s < t)
    (hτ : τ ∈ Ioo s t) : 0 ≤ eulerKernel α₁ α₂ s t τ := by
  have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos h₁ h₂
  have h3 : 0 < τ - s := by linarith [hτ.1]
  have h4 : 0 < t - τ := by linarith [hτ.2]
  have h5 : 0 < t - s := by linarith
  unfold eulerKernel
  positivity

/-- **Mass-one lemma.**  For all `α₁, α₂ > 0` and `s < t` the Euler kernel is a probability
density on `(s,t)`; in particular its total mass is `1`, not `(t-s)^{1-α₁-α₂}`. -/
theorem integral_eulerKernel_eq_one {α₁ α₂ s t : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hst : s < t) :
    ∫ τ in Ioo s t, eulerKernel α₁ α₂ s t τ = 1 := by
  have hd : (0 : ℝ) < t - s := by linarith
  have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos h₁ h₂
  have hpow : (t - s) ^ (1 - (α₁ + α₂)) * (t - s) ^ (α₁ + α₂ - 1) = 1 := by
    rw [← Real.rpow_add hd, show 1 - (α₁ + α₂) + (α₁ + α₂ - 1) = 0 from by ring, Real.rpow_zero]
  have hrw : ∀ τ : ℝ, eulerKernel α₁ α₂ s t τ
      = ((eulerBeta α₁ α₂)⁻¹ * (t - s) ^ (1 - (α₁ + α₂))) *
          ((τ - s) ^ (α₂ - 1) * (t - τ) ^ (α₁ - 1)) := by
    intro τ
    unfold eulerKernel
    ring
  simp only [hrw]
  rw [integral_const_mul, integral_Ioo_rpow_mul_rpow α₁ α₂ hst, ← eulerBeta_comm h₁ h₂]
  calc (eulerBeta α₁ α₂)⁻¹ * (t - s) ^ (1 - (α₁ + α₂)) *
        (eulerBeta α₁ α₂ * (t - s) ^ (α₁ + α₂ - 1))
      = ((eulerBeta α₁ α₂)⁻¹ * eulerBeta α₁ α₂) *
          ((t - s) ^ (1 - (α₁ + α₂)) * (t - s) ^ (α₁ + α₂ - 1)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hB.ne', hpow, one_mul]

end CauchyStieltjesUniversalPairs.BetaKernel
