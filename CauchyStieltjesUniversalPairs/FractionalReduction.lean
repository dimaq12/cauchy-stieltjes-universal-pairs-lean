/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.UniquenessModuloPolynomials

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Moment annihilation at every real order: the fractional reduction

`UniquenessModuloPolynomials` proves `momentAnnihilator_of_cauchyStieltjes_eq` unconditionally at
every **integer** order and carries the general real order in the named predicate
`MomentAnnihilator`.  This module discharges that predicate for **every real order `N > 0`**, so
that `exists_polynomial_of_momentAnnihilator` becomes unconditional on the whole half line: the
final statement proved here is `momentAnnihilator_of_cauchyStieltjes_eq_real`, and with it
`exists_polynomial_of_cauchyStieltjes_eq`, the Stieltjes–Perron uniqueness theorem modulo
polynomials, at an arbitrary real order and with no hypothesis beyond the vanishing of the
difference of the two transforms off the real axis.

## The route

Write `M = ⌊N⌋ + 1` and `γ = M - N`, so that `γ ∈ (0,1)` exactly when `N` is not an integer.

1. **Differentiation under the integral sign** (`hasDerivAt_cauchyStieltjes`).  Off the real axis
   the transform of order `N` is complex differentiable with
   `(C_N[σ])'(z) = -N · C_{N+1}[σ](z)`: the dominated differentiation theorem
   `hasDerivAt_integral_of_dominated_loc_of_deriv_le` applies on the ball of radius `|Im z|/2`
   about `z`, on which the distance to the cut stays at least `|Im z|/2` and the kernel obeys the
   uniform bound `‖(x - τ)^{-α}‖ ≤ C_z^α (1 + |τ|)^{-α}` of `norm_cpow_sub_le_ballConst`.  Since
   two functions that agree on the open set `ℂ ∖ ℝ` have the same derivative there, the equality
   of the transforms of order `N` upgrades to the equality of the transforms of order `N + 1`
   (`cauchyStieltjes_add_one_eq`).

2. **The vertical Euler–Beta ray identity** (`integral_Ioi_ray`).  Let `ε = sgn(Im z) ∈ {±1}`.
   The rotation `w + iεu = iε (u + ζ)`, `ζ = -(iε) w`, moves the ray into the right half plane,
   where `Re ζ = ε Im w > 0`; the principal branch factorises across it because the two arguments
   add up inside `(-π, π]` (`mul_cpow_ray`), and `BetaKernel.integral_Ioi_cpow_mul_add_cpow_ab`
   evaluates the resulting Euler integral.  The outcome is

   ```
   ∫_0^∞ u^{-γ} (w + i ε u)^{-(N+1)} du = (-iε)^{1-γ} B(1-γ, M) w^{-M},
   ```

   the bookkeeping being `N + 1 - (1 - γ) = N + γ = M`.

3. **Fubini along the ray** (`integral_ray_cauchyStieltjes`).  Integrating `u^{-γ}` against the
   transform of order `N + 1` along the vertical ray through `z` and exchanging the order of
   integration — legitimate because `‖z + iεu - τ‖ ≥ c_z (1 + u)` and `‖z + iεu - τ‖ ≥ c_z
   (1 + |τ|)` simultaneously (`rayLower_mul_one_add_le`, `rayLower_mul_one_add_abs_le`), whence
   the integrand is dominated by the product `u^{-γ}(1+u)^{-1} · (1+|τ|)^{-N}` of an integrable
   function of `u` and an integrable function of `τ` — turns the ray identity into

   ```
   ∫_0^∞ u^{-γ} C_{N+1}[σ](z + iεu) du = (-iε)^{1-γ} B(1-γ, M) · C_M[σ](z).
   ```

   Dividing by the nonzero constant yields `C_M[σ₁](z) = C_M[σ₂](z)` at the **integer** order `M`
   (`cauchyStieltjes_add_gamma_eq`).

4. **No loss of degree.**  For a non-integer `N` and a natural `k` one has `k + 1 < N` if and only
   if `k + 1 < M`, because `k + 1` is an integer and `⌊N⌋ < N < ⌊N⌋ + 1`.  Hence
   `MomentAnnihilator M σ₁ σ₂`, which is what step 3 feeds into
   `momentAnnihilator_of_cauchyStieltjes_eq`, is the same statement as
   `MomentAnnihilator N σ₁ σ₂`; the integer case is the existing theorem itself.

No distribution theory, no Fourier transform and no Paley–Wiener support theorem are needed:
the two steps above replace the fractional integration by parts by one honest differentiation and
one honest Euler–Beta integral.

## Order one

At order `N = 1` the degree bound `deg P < N - 1` leaves no polynomial at all, and the conclusion
is plain uniqueness: two measures of the class `M⁺_1(ℝ)` whose transforms of order `1` agree off
the real axis integrate every test function to the same value
(`integral_eq_of_cauchyStieltjes_eq_one_real`), i.e. they coincide as distributions on
`C_c^∞(ℝ)`.  This is the real-order restatement of the integer-order
`UniquenessModuloPolynomials.integral_eq_of_cauchyStieltjes_eq_one`.

## Reuse

`MemM`, `weight`, `cauchyStieltjes`, `kappa`, `one_add_abs_le_kappa_mul_norm`, `norm_cpow_sub`,
`continuous_cpow_sub`, `mem_slitPlane_sub`, `integrable_cpow_sub`, `sigmaFinite_of_memM` come from
`PositivityBelowOne`; `eulerBeta`, `eulerBeta_pos`, `norm_cpow_ofReal` and the Euler half-line
identity `integral_Ioi_cpow_mul_add_cpow_ab` come from `BetaKernel`; `MomentAnnihilator`,
`momentAnnihilator_of_cauchyStieltjes_eq`, `exists_polynomial_of_momentAnnihilator` and `IsTest`
come from `UniquenessModuloPolynomials`.  Nothing is carried over from any earlier development.
-/

namespace CauchyStieltjesUniversalPairs.FractionalReduction

open Real MeasureTheory Set Filter Topology

open scoped ContDiff

open CauchyStieltjesUniversalPairs.BetaKernel

open CauchyStieltjesUniversalPairs.PositivityBelowOne

open CauchyStieltjesUniversalPairs.EvenLatticePositivity

open CauchyStieltjesUniversalPairs.UniquenessModuloPolynomials

/-! ## The admissibility classes decrease with the order -/

/-- `M⁺_N(ℝ) ⊆ M⁺_{N'}(ℝ)` for `N ≤ N'`: the weight `(1 + |τ|)^{-N}` decreases in `N`. -/
theorem memM_mono {N N' : ℝ} (h : N ≤ N') {μ : Measure ℝ} (hμ : MemM N μ) : MemM N' μ := by
  refine hμ.mono' ((continuous_weight N').aestronglyMeasurable) (Eventually.of_forall fun τ => ?_)
  rw [Real.norm_of_nonneg (weight_nonneg N' τ), weight, weight]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg τ]) (by linarith)

/-! ## A uniform kernel bound on a ball away from the cut -/

/-- On the ball of radius `|Im z|/2` about `z` the imaginary part stays larger than `|Im z|/2`
in modulus; in particular the ball is disjoint from the cut. -/
lemma half_abs_im_lt_abs_im {z x : ℂ} (hx : dist x z < |z.im| / 2) : |z.im| / 2 < |x.im| := by
  have h1 : |x.im - z.im| ≤ ‖x - z‖ := by
    simpa using Complex.abs_im_le_norm (x - z)
  have h2 : ‖x - z‖ < |z.im| / 2 := by rwa [dist_eq_norm] at hx
  have h3 : |z.im| - |x.im| ≤ |z.im - x.im| := abs_sub_abs_le_abs_sub _ _
  have h4 : |z.im - x.im| = |x.im - z.im| := abs_sub_comm _ _
  linarith

lemma im_ne_zero_of_dist_lt {z x : ℂ} (hz : z.im ≠ 0) (hx : dist x z < |z.im| / 2) :
    x.im ≠ 0 := by
  have h := half_abs_im_lt_abs_im hx
  have hy : 0 < |z.im| := abs_pos.2 hz
  intro hcon
  rw [hcon, abs_zero] at h
  linarith

/-- The constant in the linear bound `1 + |τ| ≤ C ‖x - τ‖`, uniform for `x` in the ball of radius
`|Im z|/2` about `z`. -/
noncomputable def ballConst (z : ℂ) : ℝ := (1 + ‖z‖ + |z.im| / 2) * (2 / |z.im|) + 1

lemma one_le_ballConst {z : ℂ} (hz : z.im ≠ 0) : 1 ≤ ballConst z := by
  have hy : 0 < |z.im| := abs_pos.2 hz
  have h : 0 ≤ (1 + ‖z‖ + |z.im| / 2) * (2 / |z.im|) := by positivity
  unfold ballConst
  linarith

lemma ballConst_pos {z : ℂ} (hz : z.im ≠ 0) : 0 < ballConst z :=
  lt_of_lt_of_le one_pos (one_le_ballConst hz)

/-- The uniform linear bound on the ball of radius `|Im z|/2`. -/
lemma one_add_abs_le_ballConst_mul {z : ℂ} (hz : z.im ≠ 0) {x : ℂ}
    (hx : dist x z < |z.im| / 2) (τ : ℝ) : 1 + |τ| ≤ ballConst z * ‖x - (τ : ℂ)‖ := by
  have hy : 0 < |z.im| := abs_pos.2 hz
  have hd : ‖x - z‖ < |z.im| / 2 := by rwa [dist_eq_norm] at hx
  have h1 : |z.im| / 2 ≤ ‖x - (τ : ℂ)‖ := by
    have hlt := half_abs_im_lt_abs_im hx
    have h2 : |x.im| ≤ ‖x - (τ : ℂ)‖ := by
      have := Complex.abs_im_le_norm (x - (τ : ℂ))
      simpa using this
    linarith
  have h2 : |τ| ≤ ‖z‖ + |z.im| / 2 + ‖x - (τ : ℂ)‖ := by
    have hxn : ‖x‖ ≤ ‖z‖ + |z.im| / 2 := by
      have := norm_sub_norm_le x z
      linarith
    have h3 : ‖(τ : ℂ)‖ ≤ ‖x‖ + ‖x - (τ : ℂ)‖ := by
      have := norm_sub_le x (x - (τ : ℂ))
      simpa using this
    have h4 : ‖(τ : ℂ)‖ = |τ| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hstep : (1 : ℝ) ≤ (2 / |z.im|) * ‖x - (τ : ℂ)‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hy]
    linarith
  have hA : 0 ≤ 1 + ‖z‖ + |z.im| / 2 := by positivity
  calc 1 + |τ| ≤ (1 + ‖z‖ + |z.im| / 2) + ‖x - (τ : ℂ)‖ := by linarith
    _ ≤ (1 + ‖z‖ + |z.im| / 2) * ((2 / |z.im|) * ‖x - (τ : ℂ)‖) + ‖x - (τ : ℂ)‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hstep hA]
    _ = ballConst z * ‖x - (τ : ℂ)‖ := by unfold ballConst; ring

/-- The kernel bound, uniform on the ball of radius `|Im z|/2`: the analogue of
`norm_cpow_sub_le` with a constant that does not move with the base point. -/
lemma norm_cpow_sub_le_ballConst {α : ℝ} (hα : 0 ≤ α) {z : ℂ} (hz : z.im ≠ 0) {x : ℂ}
    (hx : dist x z < |z.im| / 2) (τ : ℝ) :
    ‖(x - (τ : ℂ)) ^ ((-α : ℝ) : ℂ)‖ ≤ ballConst z ^ α * weight α τ := by
  have hxim : x.im ≠ 0 := im_ne_zero_of_dist_lt hz hx
  have hC : 0 < ballConst z := ballConst_pos hz
  have hb : 0 < (1 + |τ|) / ballConst z := by positivity
  have hle : (1 + |τ|) / ballConst z ≤ ‖x - (τ : ℂ)‖ := by
    rw [div_le_iff₀ hC, mul_comm]
    exact one_add_abs_le_ballConst_mul hz hx τ
  have hstep : ‖x - (τ : ℂ)‖ ^ (-α) ≤ ((1 + |τ|) / ballConst z) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hb hle (by linarith)
  have hdiv : ((1 + |τ|) / ballConst z) ^ (-α) = ballConst z ^ α * weight α τ := by
    rw [Real.div_rpow (by positivity) hC.le, weight, Real.rpow_neg hC.le]
    field_simp
  rw [norm_cpow_sub α hxim τ, ← hdiv]
  exact hstep

/-! ## Differentiating the transform under the integral sign -/

/-- The derivative of the kernel in the base point: `∂_w (w - τ)^{-α} = -α (w - τ)^{-(α+1)}`. -/
lemma hasDerivAt_cpow_sub (α : ℝ) {x : ℂ} (hx : x.im ≠ 0) (τ : ℝ) :
    HasDerivAt (fun w : ℂ => (w - (τ : ℂ)) ^ ((-α : ℝ) : ℂ))
      (((-α : ℝ) : ℂ) * (x - (τ : ℂ)) ^ ((-(α + 1) : ℝ) : ℂ)) x := by
  have h1 : HasDerivAt (fun w : ℂ => w - (τ : ℂ)) 1 x := (hasDerivAt_id x).sub_const _
  have h2 := h1.cpow_const (c := ((-α : ℝ) : ℂ)) (mem_slitPlane_sub hx τ)
  have he : ((-α : ℝ) : ℂ) - 1 = ((-(α + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [he, mul_one] at h2
  exact h2

/-- **Differentiation under the integral sign.**  Off the real axis the transform of order `α` is
complex differentiable, with derivative `-α` times the transform of order `α + 1`. -/
theorem hasDerivAt_cauchyStieltjes {α : ℝ} (hα : 0 ≤ α) {μ : Measure ℝ} (hμ : MemM α μ)
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (cauchyStieltjes α μ) (((-α : ℝ) : ℂ) * cauchyStieltjes (α + 1) μ z) z := by
  have hy : 0 < |z.im| := abs_pos.2 hz
  have hμ1 : MemM (α + 1) μ := memM_mono (by linarith) hμ
  have hball : Metric.ball z (|z.im| / 2) ∈ 𝓝 z := Metric.ball_mem_nhds z (by linarith)
  have hmeas : ∀ᶠ x in 𝓝 z,
      AEStronglyMeasurable (fun τ : ℝ => (x - (τ : ℂ)) ^ ((-α : ℝ) : ℂ)) μ := by
    filter_upwards [hball] with x hx
    exact (continuous_cpow_sub
      (im_ne_zero_of_dist_lt hz (Metric.mem_ball.mp hx)) _).aestronglyMeasurable
  have hint : Integrable (fun τ : ℝ => (z - (τ : ℂ)) ^ ((-α : ℝ) : ℂ)) μ :=
    integrable_cpow_sub hα hμ hz
  have hmeas' : AEStronglyMeasurable
      (fun τ : ℝ => ((-α : ℝ) : ℂ) * (z - (τ : ℂ)) ^ ((-(α + 1) : ℝ) : ℂ)) μ :=
    ((continuous_cpow_sub hz _).aestronglyMeasurable).const_mul _
  have hbint : Integrable (fun τ : ℝ => α * (ballConst z ^ (α + 1) * weight (α + 1) τ)) μ :=
    (hμ1.const_mul _).const_mul _
  have hbound : ∀ᵐ τ : ℝ ∂μ, ∀ x ∈ Metric.ball z (|z.im| / 2),
      ‖((-α : ℝ) : ℂ) * (x - (τ : ℂ)) ^ ((-(α + 1) : ℝ) : ℂ)‖
        ≤ α * (ballConst z ^ (α + 1) * weight (α + 1) τ) := by
    refine Eventually.of_forall fun τ x hx => ?_
    rw [norm_mul]
    have h1 : ‖((-α : ℝ) : ℂ)‖ = α := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hα]
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (norm_cpow_sub_le_ballConst (by linarith) hz (Metric.mem_ball.mp hx) τ) hα
  have hdiff : ∀ᵐ τ : ℝ ∂μ, ∀ x ∈ Metric.ball z (|z.im| / 2),
      HasDerivAt (fun w : ℂ => (w - (τ : ℂ)) ^ ((-α : ℝ) : ℂ))
        (((-α : ℝ) : ℂ) * (x - (τ : ℂ)) ^ ((-(α + 1) : ℝ) : ℂ)) x :=
    Eventually.of_forall fun τ x hx =>
      hasDerivAt_cpow_sub α (im_ne_zero_of_dist_lt hz (Metric.mem_ball.mp hx)) τ
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (x : ℂ) (τ : ℝ) => (x - (τ : ℂ)) ^ ((-α : ℝ) : ℂ))
    (F' := fun (x : ℂ) (τ : ℝ) => ((-α : ℝ) : ℂ) * (x - (τ : ℂ)) ^ ((-(α + 1) : ℝ) : ℂ))
    hball hmeas hint hmeas' hbound hbint hdiff
  have hval : (∫ τ : ℝ, ((-α : ℝ) : ℂ) * (z - (τ : ℂ)) ^ ((-(α + 1) : ℝ) : ℂ) ∂μ)
      = ((-α : ℝ) : ℂ) * cauchyStieltjes (α + 1) μ z := by
    rw [integral_const_mul]
    rfl
  rw [← hval]
  exact key.2

/-- **One differentiation raises the order by one.**  If the transforms of order `α > 0` of two
admissible measures agree off the real axis, so do their transforms of order `α + 1`. -/
theorem cauchyStieltjes_add_one_eq {α : ℝ} (hα : 0 < α) {sigA sigB : Measure ℝ}
    (hA : MemM α sigA) (hB : MemM α sigB)
    (hC : ∀ z : ℂ, z.im ≠ 0 → cauchyStieltjes α sigA z = cauchyStieltjes α sigB z) :
    ∀ z : ℂ, z.im ≠ 0 → cauchyStieltjes (α + 1) sigA z = cauchyStieltjes (α + 1) sigB z := by
  intro z hz
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have heq : cauchyStieltjes α sigA =ᶠ[𝓝 z] cauchyStieltjes α sigB := by
    filter_upwards [hopen.mem_nhds hz] with w hw using hC w hw
  have hdA := hasDerivAt_cauchyStieltjes hα.le hA hz
  have hdB := hasDerivAt_cauchyStieltjes hα.le hB hz
  have hdA' : HasDerivAt (cauchyStieltjes α sigB)
      (((-α : ℝ) : ℂ) * cauchyStieltjes (α + 1) sigA z) z := heq.hasDerivAt_iff.mp hdA
  have huniq := hdA'.unique hdB
  have hne : ((-α : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero, neg_eq_zero]
    exact hα.ne'
  exact mul_left_cancel₀ hne huniq

/-! ## The vertical Euler–Beta ray identity -/

/-- The imaginary part along the vertical ray. -/
lemma im_ray_point {ε u : ℝ} {z : ℂ} :
    (z + Complex.I * (ε : ℂ) * (u : ℂ)).im = z.im + ε * u := by
  simp

lemma im_ray {ε u τ : ℝ} {z : ℂ} :
    (z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)).im = z.im + ε * u := by
  simp

lemma im_ne_zero_of_sign_pos {ε : ℝ} {z : ℂ} (hz : 0 < ε * z.im) : z.im ≠ 0 := by
  intro h
  rw [h, mul_zero] at hz
  exact lt_irrefl 0 hz

lemma ray_point_im_ne_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ} (hz : 0 < ε * z.im)
    {u : ℝ} (hu : 0 ≤ u) : (z + Complex.I * (ε : ℂ) * (u : ℂ)).im ≠ 0 := by
  rw [im_ray_point]
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  intro h
  have hzero : ε * (z.im + ε * u) = 0 := by rw [h, mul_zero]
  nlinarith

lemma ray_im_ne_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ} (hz : 0 < ε * z.im)
    {u : ℝ} (hu : 0 ≤ u) (τ : ℝ) :
    (z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)).im ≠ 0 := by
  rw [im_ray]
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  intro h
  have hzero : ε * (z.im + ε * u) = 0 := by rw [h, mul_zero]
  nlinarith

lemma abs_im_ray {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ} (hz : 0 < ε * z.im)
    {u : ℝ} (hu : 0 ≤ u) (τ : ℝ) :
    |(z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)).im| = |z.im| + u := by
  rw [im_ray]
  rcases hε with rfl | rfl
  · have hzp : 0 < z.im := by linarith [hz]
    rw [abs_of_pos (by linarith), abs_of_pos hzp]
    ring
  · have hzn : z.im < 0 := by linarith [hz]
    rw [abs_of_neg (by linarith), abs_of_neg hzn]
    ring

/-- The rotation `iε` maps the right half plane into a half plane on which the principal branch
factorises: the two arguments add up inside `(-π, π]`. -/
lemma mul_cpow_ray {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {ζ : ℂ} (hζ : 0 < ζ.re) (c : ℂ) :
    ((Complex.I * (ε : ℂ)) * ζ) ^ c = (Complex.I * (ε : ℂ)) ^ c * ζ ^ c := by
  refine Complex.mul_cpow ?_ c
  have hargζ : |Complex.arg ζ| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hζ)
  rw [abs_lt] at hargζ
  rcases hε with rfl | rfl
  · rw [show (Complex.I * ((1 : ℝ) : ℂ)) = Complex.I by push_cast; ring, Complex.arg_I]
    exact Set.mem_Ioc.2 ⟨by linarith [Real.pi_pos], by linarith⟩
  · rw [show (Complex.I * ((-1 : ℝ) : ℂ)) = -Complex.I by push_cast; ring, Complex.arg_neg_I]
    exact Set.mem_Ioc.2 ⟨by linarith, by linarith [Real.pi_pos]⟩

/-- The constant of the ray identity: `(iε)^{-(p+q)} (-iε)^{-q} = (-iε)^p`. -/
lemma cpow_ray_const (p q : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (Complex.I * (ε : ℂ)) ^ ((-(p + q) : ℝ) : ℂ) * (-(Complex.I * (ε : ℂ))) ^ ((-q : ℝ) : ℂ)
      = (-(Complex.I * (ε : ℂ))) ^ ((p : ℝ) : ℂ) := by
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hnI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.2 hI
  rcases hε with rfl | rfl
  · rw [show (Complex.I * ((1 : ℝ) : ℂ)) = Complex.I by push_cast; ring,
      Complex.cpow_def_of_ne_zero hI, Complex.cpow_def_of_ne_zero hnI,
      Complex.cpow_def_of_ne_zero hnI, Complex.log_I, Complex.log_neg_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [show (Complex.I * ((-1 : ℝ) : ℂ)) = -Complex.I by push_cast; ring, neg_neg,
      Complex.cpow_def_of_ne_zero hnI, Complex.cpow_def_of_ne_zero hI,
      Complex.cpow_def_of_ne_zero hI, Complex.log_I, Complex.log_neg_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- **The vertical Euler–Beta ray identity, general exponents.**  For `p, q > 0`, `ε = ±1` and
`w` with `ε Im w > 0`,

```
∫_0^∞ u^{p-1} (w + i ε u)^{-(p+q)} du = (-iε)^p B(p, q) w^{-q}.
```
-/
theorem integral_Ioi_cpow_mul_vertical_cpow {p q ε : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hε : ε = 1 ∨ ε = -1) {w : ℂ} (hw : 0 < ε * w.im) :
    (∫ u in Ioi (0 : ℝ), ((u : ℂ)) ^ ((p - 1 : ℝ) : ℂ)
        * (w + Complex.I * (ε : ℂ) * (u : ℂ)) ^ ((-(p + q) : ℝ) : ℂ))
      = (-(Complex.I * (ε : ℂ))) ^ ((p : ℝ) : ℂ) * (eulerBeta p q : ℂ)
          * w ^ ((-q : ℝ) : ℂ) := by
  have hεsq : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hζre : (-(Complex.I * (ε : ℂ)) * w).re = ε * w.im := by
    simp [Complex.mul_re, Complex.mul_im]
  have hζrepos : 0 < (-(Complex.I * (ε : ℂ)) * w).re := by rw [hζre]; exact hw
  have hζslit : (-(Complex.I * (ε : ℂ)) * w) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl hζrepos)
  have hcong : ∀ u ∈ Ioi (0 : ℝ),
      ((u : ℂ)) ^ ((p - 1 : ℝ) : ℂ)
          * (w + Complex.I * (ε : ℂ) * (u : ℂ)) ^ ((-(p + q) : ℝ) : ℂ)
        = (Complex.I * (ε : ℂ)) ^ ((-(p + q) : ℝ) : ℂ) *
            (((u : ℂ)) ^ ((p - 1 : ℝ) : ℂ)
              * ((-(Complex.I * (ε : ℂ)) * w) + (u : ℂ)) ^ ((-(p + q) : ℝ) : ℂ)) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have hrot : w + Complex.I * (ε : ℂ) * (u : ℂ)
        = (Complex.I * (ε : ℂ)) * ((-(Complex.I * (ε : ℂ)) * w) + (u : ℂ)) := by
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (w * (ε : ℂ) * (ε : ℂ)) * hII - w * hεsq
    have hre : 0 < ((-(Complex.I * (ε : ℂ)) * w) + (u : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re, hζre]
      linarith
    rw [hrot, mul_cpow_ray hε hre]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcong, integral_const_mul,
    integral_Ioi_cpow_mul_add_cpow_ab hp hq hζslit]
  have hsplit : (-(Complex.I * (ε : ℂ)) * w) ^ ((-q : ℝ) : ℂ)
      = (-(Complex.I * (ε : ℂ))) ^ ((-q : ℝ) : ℂ) * w ^ ((-q : ℝ) : ℂ) := by
    refine Complex.mul_cpow ?_ _
    have hargw1 : -π < Complex.arg w := Complex.neg_pi_lt_arg w
    have hargw2 : Complex.arg w ≤ π := Complex.arg_le_pi w
    rcases hε with rfl | rfl
    · have hwim : 0 < w.im := by linarith [hw]
      have hargw : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.2 hwim.le
      rw [show (-(Complex.I * ((1 : ℝ) : ℂ))) = -Complex.I by push_cast; ring, Complex.arg_neg_I]
      exact Set.mem_Ioc.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · have hwim : w.im < 0 := by linarith [hw]
      have hargw : Complex.arg w < 0 := Complex.arg_neg_iff.2 hwim
      rw [show (-(Complex.I * ((-1 : ℝ) : ℂ))) = Complex.I by push_cast; ring, Complex.arg_I]
      exact Set.mem_Ioc.2 ⟨by linarith, by linarith [Real.pi_pos]⟩
  rw [hsplit, ← mul_assoc, ← mul_assoc]
  rw [show (Complex.I * (ε : ℂ)) ^ ((-(p + q) : ℝ) : ℂ) * (eulerBeta p q : ℂ)
        * (-(Complex.I * (ε : ℂ))) ^ ((-q : ℝ) : ℂ)
      = ((Complex.I * (ε : ℂ)) ^ ((-(p + q) : ℝ) : ℂ)
          * (-(Complex.I * (ε : ℂ))) ^ ((-q : ℝ) : ℂ)) * (eulerBeta p q : ℂ) from by ring,
    cpow_ray_const p q hε]

/-- **The vertical Euler–Beta ray identity in the form used below.**  For `0 < γ < 1`, `N > 0`,
`ε = ±1` and `w` with `ε Im w > 0`,

```
∫_0^∞ u^{-γ} (w + i ε u)^{-(N+1)} du = (-iε)^{1-γ} B(1-γ, N+γ) w^{-(N+γ)},
```

with `N + 1 - (1 - γ) = N + γ`. -/
theorem integral_Ioi_ray {N γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hN : 0 < N)
    (hε : ε = 1 ∨ ε = -1) {w : ℂ} (hw : 0 < ε * w.im) :
    (∫ u in Ioi (0 : ℝ), ((u : ℂ)) ^ ((-γ : ℝ) : ℂ)
        * (w + Complex.I * (ε : ℂ) * (u : ℂ)) ^ ((-(N + 1) : ℝ) : ℂ))
      = (-(Complex.I * (ε : ℂ))) ^ ((1 - γ : ℝ) : ℂ) * (eulerBeta (1 - γ) (N + γ) : ℂ)
          * w ^ ((-(N + γ) : ℝ) : ℂ) := by
  have h := integral_Ioi_cpow_mul_vertical_cpow (p := 1 - γ) (q := N + γ) (by linarith)
    (by linarith) hε hw
  rw [show ((1 - γ) - 1 : ℝ) = -γ from by ring,
    show ((1 - γ) + (N + γ) : ℝ) = N + 1 from by ring] at h
  exact h

/-! ## Integrability along the ray -/

/-- The weight of the ray integral is integrable on `(0, ∞)`: `u^{-γ}` is integrable at the origin
because `γ < 1`, and `u^{-γ-1}` at infinity because `γ > 0`. -/
theorem integrableOn_rpow_mul_inv_one_add {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IntegrableOn (fun u : ℝ => u ^ (-γ) * (1 + u)⁻¹) (Ioi (0 : ℝ)) := by
  have hmeas : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ioi (0 : ℝ) →
      AEStronglyMeasurable (fun u : ℝ => u ^ (-γ) * (1 + u)⁻¹) (volume.restrict s) := by
    intro s hs hsub
    refine ContinuousOn.aestronglyMeasurable ?_ hs
    refine ContinuousOn.mul (continuousOn_id.rpow_const fun x hx => Or.inl ?_)
      (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun x hx => ?_)
    · exact ne_of_gt (Set.mem_Ioi.1 (hsub hx))
    · have hx0 : (0 : ℝ) < x := Set.mem_Ioi.1 (hsub hx)
      exact ne_of_gt (by linarith : (0 : ℝ) < 1 + x)
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-γ) * (1 + u)⁻¹) (Ioc (0 : ℝ) 1) := by
    have hbase : IntegrableOn (fun u : ℝ => u ^ (-γ)) (Ioc (0 : ℝ) 1) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ))
        (r := -γ) (by linarith)
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h
    refine hbase.mono' (hmeas _ measurableSet_Ioc (fun x hx => Set.mem_Ioi.2 hx.1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : (0 : ℝ) < u := hu.1
    have hp : (0 : ℝ) ≤ u ^ (-γ) := Real.rpow_nonneg hu0.le _
    have hinv : (1 + u)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      exact Or.inr (by linarith)
    have hinv0 : (0 : ℝ) ≤ (1 + u)⁻¹ := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hp hinv0)]
    nlinarith
  have h2 : IntegrableOn (fun u : ℝ => u ^ (-γ) * (1 + u)⁻¹) (Ioi (1 : ℝ)) := by
    have hbase : IntegrableOn (fun u : ℝ => u ^ (-γ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine hbase.mono' (hmeas _ measurableSet_Ioi
      (fun x hx => Set.mem_Ioi.2 (lt_trans one_pos (Set.mem_Ioi.1 hx)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    have hp : (0 : ℝ) ≤ u ^ (-γ) := Real.rpow_nonneg hu0.le _
    have hinv0 : (0 : ℝ) ≤ (1 + u)⁻¹ := by positivity
    have hsplit : u ^ (-γ - 1) = u ^ (-γ) * u⁻¹ := by
      rw [show (-γ - 1 : ℝ) = -γ + (-1) from by ring, Real.rpow_add hu0, Real.rpow_neg_one]
    have hinv : (1 + u)⁻¹ ≤ u⁻¹ := inv_anti₀ hu0 (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg hp hinv0), hsplit]
    exact mul_le_mul_of_nonneg_left hinv hp
  have hu := h1.union h2
  rwa [Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)] at hu

/-- The uniform lower constant along the vertical ray through `z`. -/
noncomputable def rayLower (z : ℂ) : ℝ := min (min |z.im| 1) (kappa z)⁻¹

lemma rayLower_pos {z : ℂ} (hz : z.im ≠ 0) : 0 < rayLower z := by
  have h1 : 0 < |z.im| := abs_pos.2 hz
  have h2 : 0 < (kappa z)⁻¹ := inv_pos.2 (kappa_pos z)
  unfold rayLower
  exact lt_min (lt_min h1 one_pos) h2

lemma rayLower_le_abs_im (z : ℂ) : rayLower z ≤ |z.im| :=
  le_trans (min_le_left _ _) (min_le_left _ _)

lemma rayLower_le_one (z : ℂ) : rayLower z ≤ 1 :=
  le_trans (min_le_left _ _) (min_le_right _ _)

lemma rayLower_le_inv_kappa (z : ℂ) : rayLower z ≤ (kappa z)⁻¹ := min_le_right _ _

/-- The first lower bound along the ray: the distance to the cut grows with the height. -/
lemma rayLower_mul_one_add_le {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ} (hz : 0 < ε * z.im)
    {u : ℝ} (hu : 0 ≤ u) (τ : ℝ) :
    rayLower z * (1 + u) ≤ ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ := by
  have hzim : z.im ≠ 0 := im_ne_zero_of_sign_pos hz
  have habs := abs_im_ray hε hz hu τ
  have h1 : |(z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)).im|
      ≤ ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ :=
    Complex.abs_im_le_norm _
  rw [habs] at h1
  have h2 := rayLower_le_abs_im z
  have h3 := rayLower_le_one z
  nlinarith [rayLower_pos hzim]

/-- The second lower bound along the ray: the distance to the cut dominates `1 + |τ|`, with the
constant of the base point, uniformly in the height. -/
lemma rayLower_mul_one_add_abs_le {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ} (hz : 0 < ε * z.im)
    {u : ℝ} (hu : 0 ≤ u) (τ : ℝ) :
    rayLower z * (1 + |τ|) ≤ ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ := by
  have hzim : z.im ≠ 0 := im_ne_zero_of_sign_pos hz
  have hy : 0 < |z.im| := abs_pos.2 hzim
  have hkpos : 0 < kappa z := kappa_pos z
  -- the imaginary part of the ray point dominates `|Im z|`
  have habs := abs_im_ray hε hz hu τ
  have h1 : |(z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)).im|
      ≤ ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ :=
    Complex.abs_im_le_norm _
  rw [habs] at h1
  have him : |z.im| ≤ ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ := by linarith
  -- the real part of the ray point is `Re z - τ`
  have hre : (z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)).re = z.re - τ := by simp
  have h2 : |z.re - τ| ≤ ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ := by
    have := Complex.abs_re_le_norm (z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ))
    rwa [hre] at this
  have h3 : |τ| ≤ |z.re| + ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ := by
    have h4 : |τ| - |z.re| ≤ |τ - z.re| := abs_sub_abs_le_abs_sub _ _
    have h5 : |τ - z.re| = |z.re - τ| := abs_sub_comm _ _
    linarith
  have hzre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hfac : (1 + ‖z‖) ≤ ((1 + ‖z‖) / |z.im|) * ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ := by
    have hnn : 0 ≤ (1 + ‖z‖) / |z.im| := by positivity
    calc (1 + ‖z‖) = ((1 + ‖z‖) / |z.im|) * |z.im| := by field_simp
      _ ≤ ((1 + ‖z‖) / |z.im|) * ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ :=
          mul_le_mul_of_nonneg_left him hnn
  have hkey : 1 + |τ| ≤ kappa z * ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ := by
    unfold kappa
    nlinarith [norm_nonneg (z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ))]
  have hinvk : (kappa z)⁻¹ * (1 + |τ|)
      ≤ ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ := by
    have h6 : (kappa z)⁻¹ * (1 + |τ|)
        ≤ (kappa z)⁻¹ * (kappa z * ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    rwa [← mul_assoc, inv_mul_cancel₀ hkpos.ne', one_mul] at h6
  have h7 : rayLower z * (1 + |τ|) ≤ (kappa z)⁻¹ * (1 + |τ|) :=
    mul_le_mul_of_nonneg_right (rayLower_le_inv_kappa z) (by positivity)
  linarith

/-- The pointwise majorant of the ray integrand: a product of an integrable function of the height
and an integrable function of the variable of the measure. -/
lemma norm_ray_integrand_le {N γ ε : ℝ} (hN : 0 < N) (hε : ε = 1 ∨ ε = -1)
    {z : ℂ} (hz : 0 < ε * z.im) {u : ℝ} (hu : 0 < u) (τ : ℝ) :
    ‖((u : ℂ)) ^ ((-γ : ℝ) : ℂ)
        * (z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)) ^ ((-(N + 1) : ℝ) : ℂ)‖
      ≤ (rayLower z ^ (-N) * (rayLower z)⁻¹) * (u ^ (-γ) * (1 + u)⁻¹) * weight N τ := by
  have hzim : z.im ≠ 0 := im_ne_zero_of_sign_pos hz
  have hc : 0 < rayLower z := rayLower_pos hzim
  have hξim : (z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)).im ≠ 0 :=
    ray_im_ne_zero hε hz hu.le τ
  have hξ0 : z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ) ≠ 0 := by
    intro h
    apply hξim
    rw [h]
    simp
  have hξpos : 0 < ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ := norm_pos_iff.2 hξ0
  have hu0 : ((u : ℂ)) ≠ 0 := by
    simpa using hu.ne'
  rw [norm_mul, norm_cpow_ofReal hu0 (-γ), norm_cpow_ofReal hξ0 (-(N + 1)),
    Complex.norm_real, Real.norm_of_nonneg hu.le]
  have hsplit : ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ ^ (-(N + 1))
      = ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ ^ (-N)
        * ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖⁻¹ := by
    rw [show (-(N + 1) : ℝ) = -N + (-1) from by ring, Real.rpow_add hξpos, Real.rpow_neg_one]
  have hb1 : ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ ^ (-N)
      ≤ rayLower z ^ (-N) * weight N τ := by
    have h := rayLower_mul_one_add_abs_le hε hz hu.le τ
    have hpos : 0 < rayLower z * (1 + |τ|) := by positivity
    have hstep := Real.rpow_le_rpow_of_nonpos hpos h (by linarith : (-N : ℝ) ≤ 0)
    have hw : (1 + |τ|) ^ (-N) = weight N τ := rfl
    rwa [Real.mul_rpow hc.le (by positivity), hw] at hstep
  have hb2 : ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖⁻¹
      ≤ (rayLower z)⁻¹ * (1 + u)⁻¹ := by
    have h := rayLower_mul_one_add_le hε hz hu.le τ
    have hpos : 0 < rayLower z * (1 + u) := by positivity
    have hstep := inv_anti₀ hpos h
    rwa [mul_inv] at hstep
  have hnn1 : (0 : ℝ) ≤ rayLower z ^ (-N) * weight N τ :=
    mul_nonneg (Real.rpow_nonneg hc.le _) (weight_nonneg N τ)
  have hnn2 : (0 : ℝ) ≤ ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖⁻¹ := by positivity
  have hnn3 : (0 : ℝ) ≤ u ^ (-γ) := Real.rpow_nonneg hu.le _
  calc u ^ (-γ) * ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ ^ (-(N + 1))
      = u ^ (-γ) * (‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖ ^ (-N)
          * ‖z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)‖⁻¹) := by rw [hsplit]
    _ ≤ u ^ (-γ) * ((rayLower z ^ (-N) * weight N τ) * ((rayLower z)⁻¹ * (1 + u)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 hnn2 hnn1) hnn3
    _ = (rayLower z ^ (-N) * (rayLower z)⁻¹) * (u ^ (-γ) * (1 + u)⁻¹) * weight N τ := by ring

/-! ## The ray integral of the transform -/

/-- **Fubini along the vertical ray.**  Integrating `u^{-γ}` against the transform of order
`N + 1` along the vertical ray through `z`, in the direction of the sign of `Im z`, returns the
transform of order `N + γ` at `z`, up to the nonzero Euler–Beta constant. -/
theorem integral_ray_cauchyStieltjes {N γ ε : ℝ} (hN : 0 < N) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε : ε = 1 ∨ ε = -1) {μ : Measure ℝ} (hμ : MemM N μ) {z : ℂ} (hz : 0 < ε * z.im) :
    (∫ u in Ioi (0 : ℝ), ((u : ℂ)) ^ ((-γ : ℝ) : ℂ)
        * cauchyStieltjes (N + 1) μ (z + Complex.I * (ε : ℂ) * (u : ℂ)))
      = (-(Complex.I * (ε : ℂ))) ^ ((1 - γ : ℝ) : ℂ) * (eulerBeta (1 - γ) (N + γ) : ℂ)
          * cauchyStieltjes (N + γ) μ z := by
  have hzim : z.im ≠ 0 := im_ne_zero_of_sign_pos hz
  have hmaj : Integrable (fun pz : ℝ × ℝ =>
      ((rayLower z ^ (-N) * (rayLower z)⁻¹) * (pz.1 ^ (-γ) * (1 + pz.1)⁻¹)) * weight N pz.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
    Integrable.mul_prod ((integrableOn_rpow_mul_inv_one_add hγ0 hγ1).const_mul _) hμ
  have : SigmaFinite μ := sigmaFinite_of_memM hN.le hμ
  have hprod : (volume.restrict (Ioi (0 : ℝ))).prod μ
      = (volume.prod μ).restrict ((Ioi (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hintf : Integrable (Function.uncurry fun (u : ℝ) (τ : ℝ) =>
      ((u : ℂ)) ^ ((-γ : ℝ) : ℂ)
        * (z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)) ^ ((-(N + 1) : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine hmaj.mono' ?_ ?_
    · rw [hprod]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod MeasurableSet.univ)
      show ContinuousOn (fun pz : ℝ × ℝ => ((pz.1 : ℂ)) ^ ((-γ : ℝ) : ℂ)
        * (z + Complex.I * (ε : ℂ) * (pz.1 : ℂ) - (pz.2 : ℂ)) ^ ((-(N + 1) : ℝ) : ℂ)) _
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.cpow_const ?_ (fun q hq => ?_)
        · fun_prop
        · exact Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using (hq.1 : (0 : ℝ) < q.1)))
      · refine ContinuousOn.cpow_const ?_ (fun q hq => ?_)
        · fun_prop
        · exact Complex.mem_slitPlane_iff.2
            (Or.inr (ray_im_ne_zero hε hz (le_of_lt (hq.1 : (0 : ℝ) < q.1)) q.2))
    · rw [hprod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with pz hpz
      exact norm_ray_integrand_le hN hε hz (hpz.1 : (0 : ℝ) < pz.1) pz.2
  have step1 : (∫ u in Ioi (0 : ℝ), ((u : ℂ)) ^ ((-γ : ℝ) : ℂ)
        * cauchyStieltjes (N + 1) μ (z + Complex.I * (ε : ℂ) * (u : ℂ)))
      = ∫ u in Ioi (0 : ℝ), ∫ τ : ℝ, ((u : ℂ)) ^ ((-γ : ℝ) : ℂ)
          * (z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)) ^ ((-(N + 1) : ℝ) : ℂ) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [cauchyStieltjes, integral_const_mul]
  have step3 : ∀ τ : ℝ, (∫ u in Ioi (0 : ℝ), ((u : ℂ)) ^ ((-γ : ℝ) : ℂ)
        * (z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)) ^ ((-(N + 1) : ℝ) : ℂ))
      = (-(Complex.I * (ε : ℂ))) ^ ((1 - γ : ℝ) : ℂ) * (eulerBeta (1 - γ) (N + γ) : ℂ)
          * (z - (τ : ℂ)) ^ ((-(N + γ) : ℝ) : ℂ) := by
    intro τ
    have hrw : ∀ u : ℝ, z + Complex.I * (ε : ℂ) * (u : ℂ) - (τ : ℂ)
        = (z - (τ : ℂ)) + Complex.I * (ε : ℂ) * (u : ℂ) := fun u => by ring
    simp only [hrw]
    refine integral_Ioi_ray hγ0 hγ1 hN hε ?_
    simpa using hz
  refine step1.trans ((integral_integral_swap hintf).trans ?_)
  refine (integral_congr_ae (Eventually.of_forall fun τ => step3 τ)).trans ?_
  rw [integral_const_mul, cauchyStieltjes]

/-! ## Raising the order by a fractional amount -/

/-- The sign of the imaginary part: the direction in which the vertical ray is taken. -/
noncomputable def imSign (z : ℂ) : ℝ := if 0 < z.im then 1 else -1

lemma imSign_eq_one_or (z : ℂ) : imSign z = 1 ∨ imSign z = -1 := by
  unfold imSign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma imSign_mul_im_pos {z : ℂ} (hz : z.im ≠ 0) : 0 < imSign z * z.im := by
  unfold imSign
  split_ifs with h
  · linarith
  · have hneg : z.im < 0 := lt_of_le_of_ne (not_lt.mp h) hz
    linarith

lemma cpow_ne_zero_of_ne_zero {x : ℂ} (hx : x ≠ 0) (c : ℂ) : x ^ c ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hx]
  exact Complex.exp_ne_zero _

/-- **The fractional order raise.**  If the transforms of order `N + 1` of two admissible measures
agree off the real axis, then so do their transforms of order `N + γ` for every `γ ∈ (0,1)`. -/
theorem cauchyStieltjes_add_gamma_eq {N γ : ℝ} (hN : 0 < N) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {sigA sigB : Measure ℝ} (hA : MemM N sigA) (hB : MemM N sigB)
    (hC : ∀ z : ℂ, z.im ≠ 0 →
      cauchyStieltjes (N + 1) sigA z = cauchyStieltjes (N + 1) sigB z) :
    ∀ z : ℂ, z.im ≠ 0 → cauchyStieltjes (N + γ) sigA z = cauchyStieltjes (N + γ) sigB z := by
  intro z hz
  have hε := imSign_eq_one_or z
  have hzε := imSign_mul_im_pos hz
  have hA' := integral_ray_cauchyStieltjes hN hγ0 hγ1 hε hA hzε
  have hB' := integral_ray_cauchyStieltjes hN hγ0 hγ1 hε hB hzε
  have hLHS : (∫ u in Ioi (0 : ℝ), ((u : ℂ)) ^ ((-γ : ℝ) : ℂ)
        * cauchyStieltjes (N + 1) sigA (z + Complex.I * ((imSign z : ℝ) : ℂ) * (u : ℂ)))
      = ∫ u in Ioi (0 : ℝ), ((u : ℂ)) ^ ((-γ : ℝ) : ℂ)
          * cauchyStieltjes (N + 1) sigB (z + Complex.I * ((imSign z : ℝ) : ℂ) * (u : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [hC _ (ray_point_im_ne_zero hε hzε (le_of_lt (hu : (0 : ℝ) < u)))]
  rw [hA', hB'] at hLHS
  have hne : (-(Complex.I * ((imSign z : ℝ) : ℂ))) ^ ((1 - γ : ℝ) : ℂ)
      * (eulerBeta (1 - γ) (N + γ) : ℂ) ≠ 0 := by
    refine mul_ne_zero (cpow_ne_zero_of_ne_zero ?_ _) ?_
    · rcases hε with h | h
      · rw [h]
        simp
      · rw [h]
        simp
    · exact_mod_cast (eulerBeta_pos (by linarith) (by linarith)).ne'
  exact mul_left_cancel₀ hne hLHS

/-! ## Moment annihilation at every real order -/

/-- **Moment annihilation holds at every real order `N > 0`, unconditionally.**  If two positive
Borel measures of the class `M⁺_N(ℝ)` have the same generalised Cauchy–Stieltjes transform of
order `N` off the real axis, then they integrate to the same value every test function all of
whose moments of order `< N - 1` vanish.

At an integer order this is `momentAnnihilator_of_cauchyStieltjes_eq`.  At a non-integer order it
is obtained from the integer order `M = ⌊N⌋ + 1` by one differentiation under the integral sign
and one vertical Euler–Beta ray integration, the degree conditions at `N` and at `M` being
identical because `k + 1 < N ↔ k + 1 < M` for every natural `k`. -/
theorem momentAnnihilator_of_cauchyStieltjes_eq_real {N : ℝ} (hN : 0 < N)
    {sigA sigB : Measure ℝ} (hA : MemM N sigA) (hB : MemM N sigB)
    (hC : ∀ z : ℂ, z.im ≠ 0 → cauchyStieltjes N sigA z = cauchyStieltjes N sigB z) :
    MomentAnnihilator N sigA sigB := by
  by_cases hfloor : (⌊N⌋₊ : ℝ) = N
  · -- integer order: the existing theorem
    have hpos : 1 ≤ ⌊N⌋₊ := by
      by_contra hcon
      have h0 : ⌊N⌋₊ = 0 := by omega
      rw [h0] at hfloor
      simp only [Nat.cast_zero] at hfloor
      exact absurd hfloor.symm hN.ne'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌊N⌋₊ = m + 1 := ⟨⌊N⌋₊ - 1, by omega⟩
    have hNm : N = ((m + 1 : ℕ) : ℝ) := by rw [← hfloor, hm]
    subst hNm
    exact momentAnnihilator_of_cauchyStieltjes_eq hA hB hC
  · -- non-integer order: the fractional reduction
    have hfl : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hN.le
    have hflt : (⌊N⌋₊ : ℝ) < N := lt_of_le_of_ne hfl hfloor
    have hlt : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
    have hγ0 : 0 < (⌊N⌋₊ : ℝ) + 1 - N := by linarith
    have hγ1 : (⌊N⌋₊ : ℝ) + 1 - N < 1 := by linarith
    have hMeq : ((⌊N⌋₊ + 1 : ℕ) : ℝ) = N + ((⌊N⌋₊ : ℝ) + 1 - N) := by push_cast; ring
    have hC1 := cauchyStieltjes_add_one_eq hN hA hB hC
    have hCM := cauchyStieltjes_add_gamma_eq hN hγ0 hγ1 hA hB hC1
    have hAM : MemM ((⌊N⌋₊ + 1 : ℕ) : ℝ) sigA := by
      rw [hMeq]
      exact memM_mono (by linarith) hA
    have hBM : MemM ((⌊N⌋₊ + 1 : ℕ) : ℝ) sigB := by
      rw [hMeq]
      exact memM_mono (by linarith) hB
    have hCM' : ∀ z : ℂ, z.im ≠ 0 →
        cauchyStieltjes ((⌊N⌋₊ + 1 : ℕ) : ℝ) sigA z
          = cauchyStieltjes ((⌊N⌋₊ + 1 : ℕ) : ℝ) sigB z := by
      rw [hMeq]
      exact hCM
    have hann := momentAnnihilator_of_cauchyStieltjes_eq (m := ⌊N⌋₊) hAM hBM hCM'
    intro ψ hψ hmom
    refine hann ψ hψ fun k hk => hmom k ?_
    have hk' : (k : ℝ) + 1 < (⌊N⌋₊ : ℝ) + 1 := by
      have : ((⌊N⌋₊ + 1 : ℕ) : ℝ) = (⌊N⌋₊ : ℝ) + 1 := by push_cast; ring
      rwa [this] at hk
    have hkm : k < ⌊N⌋₊ := by exact_mod_cast (by linarith : (k : ℝ) < (⌊N⌋₊ : ℝ))
    have hkm' : (k : ℝ) + 1 ≤ (⌊N⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkm
    linarith

/-- **Stieltjes–Perron uniqueness modulo polynomials at an arbitrary real order,
unconditionally.**  Let `N > 0` and let `sigA, sigB` be positive Borel measures on `ℝ` with
`∫ (1+|τ|)^{-N} dσ < ∞`.  If

```
∫ (z - τ)^{-N} dsigA(τ) = ∫ (z - τ)^{-N} dsigB(τ)   for every z off the real axis,
```

then there is a real polynomial `P` with `deg P < N - 1` (that is, `P.coeff k = 0` whenever
`k + 1 ≥ N`) such that `∫ φ dsigA - ∫ φ dsigB = ∫ P φ` for every test function `φ`; i.e.
`sigA - sigB = P · dτ` in the sense of distributions.  No finiteness, support, mutual singularity
or absolute continuity hypothesis is imposed on either measure, and **no hypothesis remains**: the
`MomentAnnihilator` predicate of `UniquenessModuloPolynomials` is discharged here for every real
order. -/
theorem exists_polynomial_of_cauchyStieltjes_eq {N : ℝ} (hN : 0 < N) {sigA sigB : Measure ℝ}
    (hA : MemM N sigA) (hB : MemM N sigB)
    (hC : ∀ z : ℂ, z.im ≠ 0 → cauchyStieltjes N sigA z = cauchyStieltjes N sigB z) :
    ∃ P : Polynomial ℝ, (∀ k : ℕ, N ≤ (k : ℝ) + 1 → P.coeff k = 0) ∧
      ∀ φ : ℝ → ℝ, IsTest φ →
        (∫ τ : ℝ, φ τ ∂sigA) - ∫ τ : ℝ, φ τ ∂sigB = ∫ τ : ℝ, P.eval τ * φ τ :=
  exists_polynomial_of_momentAnnihilator hN.le hA hB
    (momentAnnihilator_of_cauchyStieltjes_eq_real hN hA hB hC)

/-- **Plain uniqueness at order one.**  At `N = 1` the degree bound `deg P < N - 1` admits no
polynomial whatsoever, and the conclusion of the uniqueness theorem is that the two measures
integrate *every* test function to the same value: `sigA = sigB` as distributions on `C_c^∞(ℝ)`.
There is no polynomial freedom at this order, and none can be added: a nonzero constant density
is not in `M⁺_1(ℝ)` (`not_integrable_pow_mul_weight` at `k = 0`). -/
theorem integral_eq_of_cauchyStieltjes_eq_one_real {sigA sigB : Measure ℝ}
    (hA : MemM 1 sigA) (hB : MemM 1 sigB)
    (hC : ∀ z : ℂ, z.im ≠ 0 → cauchyStieltjes 1 sigA z = cauchyStieltjes 1 sigB z)
    {φ : ℝ → ℝ} (hφ : IsTest φ) : ∫ τ : ℝ, φ τ ∂sigA = ∫ τ : ℝ, φ τ ∂sigB := by
  refine momentAnnihilator_of_cauchyStieltjes_eq_real one_pos hA hB hC φ hφ fun k hk => ?_
  exfalso
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

end CauchyStieltjesUniversalPairs.FractionalReduction
