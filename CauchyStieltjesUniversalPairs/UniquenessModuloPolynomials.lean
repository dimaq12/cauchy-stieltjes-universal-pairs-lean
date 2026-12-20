/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.EvenLatticePositivity

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Stieltjes–Perron uniqueness modulo polynomials

With `M⁺_N(ℝ)` (`MemM`) and `C_N[μ]` (`cauchyStieltjes`) as in `PositivityBelowOne`, this module
proves the uniqueness statement that drives every *negative* half of the characterisation of
universal exponent pairs: a difference of two measures of the class `M⁺_N(ℝ)` annihilated by the
transform of order `N` is a polynomial of degree `< N - 1`.

## The two statements proved here

* `exists_polynomial_of_cauchyStieltjes_eq_natCast` — **unconditional at every integer order.**
  For `n ≥ 1`, positive Borel measures `σ₁, σ₂` with `∫ (1+|τ|)^{-n} dσ_j < ∞` and
  `C_n[σ₁](z) = C_n[σ₂](z)` for all `z ∈ ℂ ∖ ℝ`, there is a real polynomial `P` with
  `P.coeff k = 0` whenever `k + 1 ≥ n` — i.e. `deg P < n - 1` — such that

  ```
  ∫ φ dσ₁ - ∫ φ dσ₂ = ∫ P(τ) φ(τ) dτ   for every test function φ ∈ C_c^∞(ℝ).
  ```

* `exists_polynomial_of_momentAnnihilator` — **at an arbitrary real order `N > 0`, conditionally.**
  The same conclusion, with `deg P < N - 1` spelled as `P.coeff k = 0` whenever `k + 1 ≥ N`, from
  the hypothesis `MomentAnnihilator N σ₁ σ₂` in place of the vanishing of the transform.

`MomentAnnihilator N σ₁ σ₂` says that `σ₁` and `σ₂` integrate every test function whose moments of
order `< N - 1` vanish to the same value.  It is exactly the output of the Stieltjes–Perron
inversion at order `N`.  At an integer order it is proved below from the vanishing of the transform
(`momentAnnihilator_of_cauchyStieltjes_eq`).  At a non-integer order it is **also** a theorem, but
of the companion module: `FractionalReduction.momentAnnihilator_of_cauchyStieltjes_eq_real`
discharges it for every real `N > 0` by one differentiation under the integral sign followed by a
vertical Euler–Beta ray integral, which reduces the order to the integer `⌊N⌋ + 1` with no loss of
degree.  No distributional Fourier transform and no Paley–Wiener support theorem are needed, and
this module's hypothesis is therefore not an open input of the repository.

## Why the statement is phrased with two positive measures and a dual conclusion

Two formulation traps have to be met head on.

1. **`MeasureTheory.SignedMeasure` is finite-valued**, whereas the object of the theorem is not:
   already the conclusion `σ = P · dτ` with `P` a nonzero polynomial is an infinite signed
   measure.  The hypothesis is therefore carried by a *pair* `σ₁, σ₂` of positive measures, each in
   the class `M⁺_N(ℝ)`, and the conclusion compares them.  **What this covers:** every difference
   `σ₁ - σ₂` of two members of `M⁺_N(ℝ)`, with no finiteness, support, absolute continuity or
   mutual singularity hypothesis; in particular `σ₁, σ₂` are *not* assumed to be the Jordan parts
   of anything, so no Hahn decomposition is needed to apply the theorem.  **What it does not
   cover:** a locally finite signed measure of unbounded variation whose positive and negative
   parts individually fail `∫ (1+|τ|)^{-N} d σ^± < ∞` while the difference is still tempered — such
   a `σ` is outside the class, and both the hypothesis `C_N[σ] = 0` and the conclusion would have
   to be read as principal values.
2. **The conclusion is an identity of distributions.**  `∫ φ dσ₁ - ∫ φ dσ₂ = ∫ P φ` for all
   `φ ∈ C_c^∞(ℝ)` is precisely "`σ₁ - σ₂ = P · dτ`" in the sense of distributions, and it is the
   form in which the negative results consume the theorem: pairing with a *nonnegative* test
   function turns the positivity of `σ₁` into the pointwise inequality `f + P ≥ 0` that the
   homogeneous scaling argument then contradicts.  Upgrading it to an equality of measures,
   `σ₁ + (P⁻ · dτ) = σ₂ + (P⁺ · dτ)`, needs two further steps that are **not** carried out here:
   mollification, to pass from `C_c^∞` to `C_c`, and the Riesz–Markov uniqueness theorem
   `MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported`.  Both are routine but neither
   is free, and the dual form is the honest statement of what is proved.

## The degree bound, and the integrability hypothesis

The bound asserted in the problem description — polynomials of degree **strictly below `N - 1`** —
is correct, and the integrability hypothesis `∫ (1+|t|)^{-N} d|σ| < ∞` is exactly the right one:
the two are equivalent.  Indeed `integrable_pow_mul_weight` and `not_integrable_pow_mul_weight`
show

```
∫ |t|^k (1+|t|)^{-N} dt < ∞   ⟺   k + 1 < N,
```

so a polynomial density of degree `k` lies in the class `M⁺_N` exactly when `k < N - 1`.  The bound
is therefore neither an extra hypothesis nor improvable: it is forced by the hypothesis itself, and
in the other direction the freedom is genuine — at an integer order `n` a polynomial density of
degree `≤ n - 2` is annihilated by `C_n`, which is
`EvenLatticePositivity.integral_polynomial_mul_inv_pow_eq_zero`.  For integer `N = n` the bound
reads `deg P ≤ n - 2`; for non-integer `N` it reads `deg P ≤ ⌈N⌉ - 2`.  At `N = 1` it leaves no
polynomial at all, and the theorem degenerates to plain uniqueness
(`integral_eq_of_cauchyStieltjes_eq_one`).

## The proof at an integer order

Write `n = m + 1`.  For a test function `φ` and `y > 0` put

```
K_y(τ) = ∫_ℝ φ(x) [ (x + iy - τ)^{-n} - (x - iy - τ)^{-n} ] dx     (`kernelMean`).
```

* **Fubini** (`integral_kernelMean_eq`).  For each fixed `x` the hypothesis at the two points
  `x ± iy` gives `∫ K dσ₁ = ∫ K dσ₂`; the double integral converges absolutely because
  `‖(x ± iy - τ)^{-n}‖ ≤ κ^n (1+|τ|)^{-n}` uniformly for `x` in the support of `φ`
  (`norm_cker_le_near`), so the order of integration may be exchanged.  This is the only place
  where the vanishing of the transform enters.
* **Integration by parts in the base point** (`integral_test_mul_cker_iterate`).  Since
  `∂_x (x + c)^{-k} = -k (x+c)^{-k-1}`, `m` integrations by parts move all but one power of the
  kernel onto `φ`, with no boundary terms: `K_y = (1/m!) ∫ φ^{(m)}(x) [ (x+iy-τ)^{-1} - c.c. ] dx`.
* **The Poisson kernel** (`cker_one_sub`, `kernelMean_eq`).  The remaining difference is
  `-2iy / ((x-τ)^2 + y^2)`, so `K_y = (-2i/m!) · P_y[φ^{(m)}](τ)` with
  `P_y[ψ](τ) = ∫ ψ(x) y/((x-τ)^2+y^2) dx` (`poissonMean`), an unnormalised Poisson integral.
* **The boundary limit** (`tendsto_integral_poissonMean`).  `P_y[ψ](τ) → π ψ(τ)` pointwise as
  `y ↓ 0`, by the substitution `x = τ + y u` and dominated convergence against
  `‖ψ‖_∞ (1+u^2)^{-1}`.  Dominated convergence in `τ` needs a *single* `σ`-integrable majorant,
  uniform in `y ∈ (0,1]`, and this is where the two descriptions of `K_y` are played against each
  other (`exists_bound_poissonMean`): on a bounded set of `τ` one uses `|P_y[ψ]| ≤ π ‖ψ‖_∞`, and
  far out one uses the `n`-th power kernel, which decays like `(1+|τ|)^{-n}` — the Poisson form
  alone only gives `(1+|τ|)^{-2}` and would fail for `n ≥ 3`.
* **Conclusion** (`integral_iterate_deriv_eq_of_cauchyStieltjes_eq`).  Hence
  `∫ φ^{(m)} dσ₁ = ∫ φ^{(m)} dσ₂` for every test function `φ`.  Since a test function with
  vanishing moments of order `< m` is an `m`-th derivative of a test function
  (`exists_test_iterate_deriv_eq`, proved by iterating the compactly supported antiderivative
  `exists_test_deriv_eq`), this is `MomentAnnihilator n σ₁ σ₂`.
* **The polynomial** (`exists_coeff_of_vanishing_on_moment_kernel`).  A functional on test
  functions vanishing on the kernel of the first `m` moments is a linear combination of those
  moments: strip them one at a time against the reference functions
  `exists_test_mom_single`, whose existence is the triangularity of the moment matrix of the
  successive derivatives of a bump.  The coefficients are the coefficients of `P`.

## Reuse

`MemM`, `weight`, `cauchyStieltjes`, `isLocallyFiniteMeasure_of_memM`, `sigmaFinite_of_memM`,
`integrable_cpow_sub`, `weight_nonneg`, `continuous_weight` are taken from
`PositivityBelowOne`, and `cpow_neg_natCast`, `weight_natCast` from `EvenLatticePositivity`.  The
Euler–Beta kernel of `BetaKernel` and the Euler segment identity of `PositivityBelowOne` are *not*
used: the route to uniqueness is harmonic (Poisson means at the boundary), not algebraic, and the
Beta kernel plays no role in it.  **No declaration is carried over from the earlier
Bernstein–Cauchy–Stieltjes development**: it contains no Stieltjes–Perron inversion, no
distribution theory and no test-function calculus, so nothing there is applicable
(`CauchyProductIntegerLatticeComplete.signed_exterior_representation` is a statement about a
regularised integral, not an inversion theorem).
-/

namespace CauchyStieltjesUniversalPairs.UniquenessModuloPolynomials

open Real MeasureTheory Set Filter Topology

open scoped ContDiff

open CauchyStieltjesUniversalPairs.BetaKernel

open CauchyStieltjesUniversalPairs.PositivityBelowOne

open CauchyStieltjesUniversalPairs.EvenLatticePositivity

/-! ## Test functions -/

/-- A **test function** on the line: infinitely differentiable with compact support. -/
structure IsTest (f : ℝ → ℝ) : Prop where
  /-- A test function is infinitely differentiable. -/
  contDiff : ContDiff ℝ ∞ f
  /-- A test function has compact support. -/
  hasCompactSupport : HasCompactSupport f

lemma IsTest.continuous {f : ℝ → ℝ} (h : IsTest f) : Continuous f := h.contDiff.continuous

lemma IsTest.contDiffOne {f : ℝ → ℝ} (h : IsTest f) : ContDiff ℝ 1 f := by
  have h1 := contDiff_infty.mp h.contDiff 1
  exact_mod_cast h1

lemma IsTest.deriv {f : ℝ → ℝ} (h : IsTest f) : IsTest (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp h.contDiff).2, h.hasCompactSupport.deriv⟩

lemma IsTest.iterate_deriv {f : ℝ → ℝ} (h : IsTest f) (k : ℕ) :
    IsTest (_root_.deriv^[k] f) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv

lemma IsTest.const_mul {f : ℝ → ℝ} (h : IsTest f) (a : ℝ) : IsTest (fun x => a * f x) :=
  ⟨contDiff_const.mul h.contDiff, h.hasCompactSupport.mul_left⟩

lemma IsTest.sub {f g : ℝ → ℝ} (hf : IsTest f) (hg : IsTest g) : IsTest (fun x => f x - g x) :=
  ⟨hf.contDiff.sub hg.contDiff, hf.hasCompactSupport.sub hg.hasCompactSupport⟩

/-- A compactly supported function vanishes outside a symmetric interval. -/
lemma exists_support_bound {E : Type*} [TopologicalSpace E] [Zero E] {f : ℝ → E}
    (h : HasCompactSupport f) : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → f x = 0 := by
  obtain ⟨r, hr⟩ := (IsCompact.isBounded h).subset_closedBall (0 : ℝ)
  refine ⟨|r| + 1, by positivity, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have hx' := hr hmem
  rw [Real.closedBall_eq_Icc] at hx'
  have h1 : x ≤ r := by simpa using hx'.2
  have h2 : -r ≤ x := by simpa using hx'.1
  have h3 : |x| ≤ r := abs_le.2 ⟨h2, h1⟩
  have h4 : r ≤ |r| := le_abs_self r
  linarith

/-- A test function is bounded. -/
lemma IsTest.exists_bound {f : ℝ → ℝ} (h : IsTest f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (f := f) (s := tsupport f)
    h.hasCompactSupport h.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have h1 : |f x| ≤ C := by simpa using hC x hx
    exact le_trans h1 (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

/-- A test function is integrable against every measure that is finite on compact sets. -/
lemma IsTest.integrable {f : ℝ → ℝ} (h : IsTest f) (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    Integrable f μ :=
  h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport

lemma IsTest.integrable_pow_mul {f : ℝ → ℝ} (h : IsTest f) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * f x) :=
  ((continuous_pow k).mul h.continuous).integrable_of_hasCompactSupport
    h.hasCompactSupport.mul_left

/-! ## Integration by parts on the line -/

/-- **Integration by parts on the line** with one compactly supported factor: for `F` of class
`C¹` with compact support and `u` of class `C¹`, `∫ (F' u + F u') = 0`. -/
theorem integral_deriv_mul_add_mul_deriv {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {F u : ℝ → A} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hu : ContDiff ℝ 1 u) : ∫ x : ℝ, (deriv F x * u x + F x * deriv u x) = 0 := by
  obtain ⟨R₁, hR₁pos, hR₁⟩ := exists_support_bound hFc
  obtain ⟨R₂, hR₂pos, hR₂⟩ := exists_support_bound hFc.deriv
  set R : ℝ := max R₁ R₂ with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le hR₁pos (le_max_left _ _)
  have hFz : ∀ x : ℝ, R ≤ |x| → F x = 0 := fun x hx =>
    hR₁ x (le_trans (le_max_left _ _) hx)
  have hdFz : ∀ x : ℝ, R ≤ |x| → deriv F x = 0 := fun x hx =>
    hR₂ x (le_trans (le_max_right _ _) hx)
  have hzero : ∀ x : ℝ, x ∉ Ioc (-R) R → deriv F x * u x + F x * deriv u x = 0 := by
    intro x hx
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    have habs : R ≤ |x| := by
      rcases hx with h | h
      · exact le_trans (by linarith : R ≤ -x) (neg_le_abs x)
      · exact le_trans h.le (le_abs_self x)
    rw [hFz x habs, hdFz x habs]
    simp
  have key : ∫ x in (-R)..R, (deriv F x * u x + F x * deriv u x)
      = F R * u R - F (-R) * u (-R) :=
    intervalIntegral.integral_deriv_mul_eq_sub
      (fun x _ => (hF.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ => (hu.differentiable one_ne_zero x).hasDerivAt)
      ((hF.continuous_deriv le_rfl).intervalIntegrable _ _)
      ((hu.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [hFz R (by rw [abs_of_pos hRpos]), hFz (-R) (by rw [abs_neg, abs_of_pos hRpos]),
    zero_mul, zero_mul, sub_zero] at key
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← intervalIntegral.integral_of_le (by linarith : (-R : ℝ) ≤ R), key]

/-- Integration by parts for real test functions against a `C¹` factor. -/
theorem integral_deriv_mul_eq_neg {f g : ℝ → ℝ} (hf : IsTest f) (hg : ContDiff ℝ 1 g) :
    ∫ x : ℝ, deriv f x * g x = -∫ x : ℝ, f x * deriv g x := by
  have h := integral_deriv_mul_add_mul_deriv hf.contDiffOne hf.hasCompactSupport hg
  have h1 : Integrable (fun x : ℝ => deriv f x * g x) :=
    ((hf.contDiffOne.continuous_deriv le_rfl).mul (hg.continuous)).integrable_of_hasCompactSupport
      (hf.hasCompactSupport.deriv.mul_right)
  have h2 : Integrable (fun x : ℝ => f x * deriv g x) :=
    (hf.continuous.mul (hg.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hf.hasCompactSupport.mul_right
  rw [integral_add h1 h2] at h
  linarith

/-! ## Moments -/

/-- The `k`-th moment `∫ x^k f(x) dx` of a test function. -/
noncomputable def mom (k : ℕ) (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, x ^ k * f x

lemma mom_const_mul {f : ℝ → ℝ} (a : ℝ) (k : ℕ) :
    mom k (fun x => a * f x) = a * mom k f := by
  unfold mom
  rw [show (fun x : ℝ => x ^ k * (a * f x)) = fun x : ℝ => a * (x ^ k * f x) from
    funext fun x => by ring, integral_const_mul]

lemma mom_sub {f g : ℝ → ℝ} (hf : IsTest f) (hg : IsTest g) (k : ℕ) :
    mom k (fun x => f x - g x) = mom k f - mom k g := by
  unfold mom
  rw [show (fun x : ℝ => x ^ k * (f x - g x))
      = fun x : ℝ => x ^ k * f x - x ^ k * g x from funext fun x => by ring,
    integral_sub (hf.integrable_pow_mul k) (hg.integrable_pow_mul k)]

/-- **Moments of a derivative.**  `∫ x^j f'(x) dx = -j ∫ x^{j-1} f(x) dx`. -/
theorem mom_deriv {f : ℝ → ℝ} (hf : IsTest f) (j : ℕ) :
    mom j (deriv f) = -(j : ℝ) * mom (j - 1) f := by
  have hpow : ContDiff ℝ 1 (fun x : ℝ => x ^ j) := by fun_prop
  have hibp := integral_deriv_mul_eq_neg hf hpow
  have hdpow : ∀ x : ℝ, deriv (fun x : ℝ => x ^ j) x = (j : ℝ) * x ^ (j - 1) := by
    intro x
    simp
  have hL : mom j (deriv f) = ∫ x : ℝ, deriv f x * x ^ j := by
    unfold mom
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hR : ∫ x : ℝ, f x * deriv (fun x : ℝ => x ^ j) x = (j : ℝ) * mom (j - 1) f := by
    rw [show (fun x : ℝ => f x * deriv (fun x : ℝ => x ^ j) x)
        = fun x : ℝ => (j : ℝ) * (x ^ (j - 1) * f x) from
      funext fun x => by rw [hdpow x]; ring, integral_const_mul]
    rfl
  rw [hL, hibp, hR]
  ring

/-! ## A reference test function with a single prescribed moment -/

/-- The normalised standard bump on the interval `(-2,2)`: a test function of total mass `1`. -/
noncomputable def stdBump : ℝ → ℝ :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)).normed volume

lemma isTest_stdBump : IsTest stdBump :=
  ⟨ContDiffBump.contDiff_normed (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) (n := ⊤),
    ContDiffBump.hasCompactSupport_normed (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ))⟩

lemma mom_zero_stdBump : mom 0 stdBump = 1 := by
  have h := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)).integral_normed
    (μ := (volume : Measure ℝ))
  unfold mom stdBump
  simpa using h

/-- For every `m` there is a test function whose moments of order `< m` vanish and whose `m`-th
moment is `1`.  (Take the `m`-th derivative of a bump, normalised.) -/
theorem exists_test_mom_single (m : ℕ) :
    ∃ ψ : ℝ → ℝ, IsTest ψ ∧ (∀ k, k < m → mom k ψ = 0) ∧ mom m ψ = 1 := by
  induction m with
  | zero => exact ⟨stdBump, isTest_stdBump, fun k hk => absurd hk (Nat.not_lt_zero k),
      mom_zero_stdBump⟩
  | succ m ih =>
    obtain ⟨ψ, hψ, hlow, htop⟩ := ih
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    refine ⟨fun x => (-1 / ((m : ℝ) + 1)) * deriv ψ x, hψ.deriv.const_mul _, fun k hk => ?_, ?_⟩
    · rw [mom_const_mul, mom_deriv hψ]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · have : mom (k - 1) ψ = 0 := hlow _ (by omega)
        rw [this]
        ring
    · rw [mom_const_mul, mom_deriv hψ]
      have hk1 : m + 1 - 1 = m := by omega
      rw [hk1, htop]
      push_cast
      field_simp

/-! ## Antiderivatives of test functions -/

/-- A test function with vanishing total integral has a test antiderivative. -/
theorem exists_test_deriv_eq {ψ : ℝ → ℝ} (hψ : IsTest ψ) (h0 : mom 0 ψ = 0) :
    ∃ G : ℝ → ℝ, IsTest G ∧ deriv G = ψ := by
  obtain ⟨R, hRpos, hR⟩ := exists_support_bound hψ.hasCompactSupport
  refine ⟨fun x => ∫ t in (-R)..x, ψ t, ⟨?_, ?_⟩, ?_⟩
  · -- smoothness
    have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ∫ t in (-R)..x, ψ t) (ψ x) x := fun x =>
      (hψ.continuous.integral_hasStrictDerivAt (-R) x).hasDerivAt
    have hdiff : Differentiable ℝ (fun x : ℝ => ∫ t in (-R)..x, ψ t) := fun x =>
      (hderiv x).differentiableAt
    have hd : deriv (fun x : ℝ => ∫ t in (-R)..x, ψ t) = ψ := funext fun x => (hderiv x).deriv
    exact contDiff_infty_iff_deriv.mpr ⟨hdiff, by rw [hd]; exact hψ.contDiff⟩
  · -- compact support
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · -- `x < -R`
      have hz : ∀ t ∈ uIcc x (-R), ψ t = 0 := by
        intro t ht
        rw [uIcc_of_le h.le, mem_Icc] at ht
        refine hR t ?_
        have : t ≤ -R := ht.2
        exact le_trans (by linarith : R ≤ -t) (neg_le_abs t)
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr hz]
      simp
    · -- `R < x`
      have hsplit : (∫ t in (-R)..x, ψ t) = (∫ t in (-R)..R, ψ t) + ∫ t in R..x, ψ t :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hψ.continuous.intervalIntegrable _ _) (hψ.continuous.intervalIntegrable _ _)).symm
      have hz : ∀ t ∈ uIcc R x, ψ t = 0 := by
        intro t ht
        rw [uIcc_of_le h.le, mem_Icc] at ht
        exact hR t (le_trans ht.1 (le_abs_self t))
      have hfull : (∫ t in (-R)..R, ψ t) = ∫ t : ℝ, ψ t := by
        rw [intervalIntegral.integral_of_le (by linarith : (-R : ℝ) ≤ R)]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h' | h'
        · exact hR t (le_trans (by linarith : R ≤ -t) (neg_le_abs t))
        · exact hR t (le_trans h'.le (le_abs_self t))
      have h0' : (∫ t : ℝ, ψ t) = 0 := by
        have : mom 0 ψ = ∫ t : ℝ, ψ t := by
          unfold mom
          exact integral_congr_ae (Eventually.of_forall fun t => by ring)
        rw [← this, h0]
      rw [hsplit, intervalIntegral.integral_congr hz, hfull, h0']
      simp
  · exact funext fun x => ((hψ.continuous.integral_hasStrictDerivAt (-R) x).hasDerivAt).deriv

/-- **Test functions with vanishing moments of order `< m` are `m`-th derivatives.** -/
theorem exists_test_iterate_deriv_eq (m : ℕ) {ψ : ℝ → ℝ} (hψ : IsTest ψ)
    (hmom : ∀ k, k < m → mom k ψ = 0) : ∃ φ : ℝ → ℝ, IsTest φ ∧ deriv^[m] φ = ψ := by
  induction m generalizing ψ with
  | zero => exact ⟨ψ, hψ, by simp⟩
  | succ m ih =>
    obtain ⟨G, hG, hGd⟩ := exists_test_deriv_eq hψ (hmom 0 (Nat.succ_pos m))
    have hGmom : ∀ k, k < m → mom k G = 0 := by
      intro k hk
      have h1 := mom_deriv hG (k + 1)
      rw [hGd] at h1
      have h2 : mom (k + 1) ψ = 0 := hmom (k + 1) (by omega)
      rw [h2] at h1
      simp only [Nat.add_sub_cancel] at h1
      have h4 : (-((k : ℝ) + 1)) * mom k G = 0 := by push_cast at h1 ⊢; linarith
      rcases mul_eq_zero.mp h4 with h | h
      · exact absurd h (by intro hcon; nlinarith [Nat.cast_nonneg (α := ℝ) k])
      · exact h
    obtain ⟨φ, hφ, hφd⟩ := ih hG hGmom
    exact ⟨φ, hφ, by rw [Function.iterate_succ_apply', hφd, hGd]⟩

/-! ## The polynomial bridge -/

/-- **From moment annihilation to a polynomial.**  A functional on test functions that is linear
(in the weak sense recorded by `hsub`) and vanishes on every test function with vanishing moments
of order `< m` is given by a fixed list of `m` coefficients paired against the moments. -/
theorem exists_coeff_of_vanishing_on_moment_kernel (L : (ℝ → ℝ) → ℝ)
    (hsub : ∀ f g : ℝ → ℝ, IsTest f → IsTest g → ∀ a : ℝ,
      L (fun x => f x - a * g x) = L f - a * L g) :
    ∀ m : ℕ, (∀ ψ : ℝ → ℝ, IsTest ψ → (∀ k, k < m → mom k ψ = 0) → L ψ = 0) →
      ∃ c : ℕ → ℝ, ∀ φ : ℝ → ℝ, IsTest φ → L φ = ∑ k ∈ Finset.range m, c k * mom k φ := by
  intro m
  induction m generalizing L with
  | zero =>
    intro hker
    exact ⟨fun _ => 0, fun φ hφ => by simpa using hker φ hφ (fun k hk => absurd hk
      (Nat.not_lt_zero k))⟩
  | succ m ih =>
    intro hker
    obtain ⟨ψ₀, hψ₀, hlow, htop⟩ := exists_test_mom_single m
    set c₀ : ℝ := L ψ₀ with hc₀
    set L' : (ℝ → ℝ) → ℝ := fun φ => L φ - c₀ * mom m φ with hL'
    have hsub' : ∀ f g : ℝ → ℝ, IsTest f → IsTest g → ∀ a : ℝ,
        L' (fun x => f x - a * g x) = L' f - a * L' g := by
      intro f g hf hg a
      have hm : mom m (fun x => f x - a * g x) = mom m f - a * mom m g := by
        rw [show (fun x => f x - a * g x) = (fun x => f x - (a * g x)) from rfl,
          mom_sub hf (hg.const_mul a) m, mom_const_mul]
      rw [hL']
      simp only
      rw [hsub f g hf hg a, hm]
      ring
    have hker' : ∀ ψ : ℝ → ℝ, IsTest ψ → (∀ k, k < m → mom k ψ = 0) → L' ψ = 0 := by
      intro ψ hψ hmom
      have hχ : IsTest (fun x => ψ x - mom m ψ * ψ₀ x) := hψ.sub (hψ₀.const_mul _)
      have hχmom : ∀ k, k < m + 1 → mom k (fun x => ψ x - mom m ψ * ψ₀ x) = 0 := by
        intro k hk
        rw [show (fun x => ψ x - mom m ψ * ψ₀ x) = (fun x => ψ x - (mom m ψ * ψ₀ x)) from rfl,
          mom_sub hψ (hψ₀.const_mul _) k, mom_const_mul]
        rcases Nat.lt_or_ge k m with hkm | hkm
        · rw [hmom k hkm, hlow k hkm]
          ring
        · have hkm' : k = m := by omega
          subst hkm'
          rw [htop]
          ring
      have h1 := hker _ hχ hχmom
      rw [hsub ψ ψ₀ hψ hψ₀ (mom m ψ)] at h1
      rw [hL']
      simp only
      linarith
    obtain ⟨c, hc⟩ := ih L' hsub' hker'
    refine ⟨Function.update c m c₀, fun φ hφ => ?_⟩
    have hcong : ∀ k ∈ Finset.range m, Function.update c m c₀ k * mom k φ = c k * mom k φ := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [Function.update_of_ne (by omega : k ≠ m)]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl hcong, ← hc φ hφ, Function.update_self, hL']
    ring

/-! ## The Cauchy kernel as a function of the real base point -/

/-- The complex number `i y - τ`, so that `x + (i y - τ) = (x + i y) - τ`. -/
noncomputable def cpt (y τ : ℝ) : ℂ := Complex.I * (y : ℂ) - (τ : ℂ)

/-- The `k`-th power kernel `((x + c)^k)⁻¹`, viewed as a function of the real variable `x`. -/
noncomputable def cker (c : ℂ) (k : ℕ) (x : ℝ) : ℂ := ((x : ℂ) + c)⁻¹ ^ k

lemma add_cpt_re (y τ x : ℝ) : ((x : ℂ) + cpt y τ).re = x - τ := by
  simp only [cpt, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma add_cpt_im (y τ x : ℝ) : ((x : ℂ) + cpt y τ).im = y := by
  simp [cpt, Complex.add_im, Complex.sub_im, Complex.mul_im]

lemma cpt_im (y τ : ℝ) : (cpt y τ).im = y := by
  simp [cpt, Complex.sub_im, Complex.mul_im]

lemma add_cpt_ne_zero {y : ℝ} (hy : y ≠ 0) (τ x : ℝ) : (x : ℂ) + cpt y τ ≠ 0 := by
  intro h
  have h1 : ((x : ℂ) + cpt y τ).im = 0 := by rw [h]; simp
  rw [add_cpt_im] at h1
  exact hy h1

lemma norm_cker (c : ℂ) (k : ℕ) (x : ℝ) : ‖cker c k x‖ = (‖(x : ℂ) + c‖⁻¹) ^ k := by
  rw [cker, norm_pow, norm_inv]

/-- The basic kernel bound: a linear lower bound `1 + |τ| ≤ κ ‖x + c‖` upgrades to the weight
bound `‖cker c k x‖ ≤ κ^k (1+|τ|)^{-k}`. -/
lemma norm_cker_le_of {c : ℂ} {κ τ : ℝ} (hκ : 0 < κ) (x : ℝ) (k : ℕ)
    (h : 1 + |τ| ≤ κ * ‖(x : ℂ) + c‖) : ‖cker c k x‖ ≤ κ ^ k * weight (k : ℝ) τ := by
  have hb : (0 : ℝ) < 1 + |τ| := by positivity
  have hw : 0 < ‖(x : ℂ) + c‖ := by nlinarith [norm_nonneg ((x : ℂ) + c)]
  have hinv : ‖(x : ℂ) + c‖⁻¹ ≤ κ / (1 + |τ|) := by
    rw [inv_le_iff_one_le_mul₀ hw, div_mul_eq_mul_div, le_div_iff₀ hb]
    linarith
  rw [norm_cker, weight_natCast]
  calc (‖(x : ℂ) + c‖⁻¹) ^ k ≤ (κ / (1 + |τ|)) ^ k :=
        pow_le_pow_left₀ (by positivity) hinv k
    _ = κ ^ k * ((1 + |τ|) ^ k)⁻¹ := by rw [div_pow]; ring

/-- The kernel bound for `x` in a fixed compact set, uniformly in `τ`. -/
lemma norm_cker_le_near {R y : ℝ} (hR : 0 < R) (hy : 0 < y) {x : ℝ} (hx : |x| ≤ R) (τ : ℝ)
    (k : ℕ) : ‖cker (cpt y τ) k x‖ ≤ ((1 + R) / y + 1) ^ k * weight (k : ℝ) τ := by
  set w : ℂ := (x : ℂ) + cpt y τ with hwdef
  have h1 : y ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w
    rw [hwdef, add_cpt_im] at this
    exact le_trans (le_abs_self y) this
  have h2 : |x - τ| ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    rwa [hwdef, add_cpt_re] at this
  have hκ : 0 < (1 + R) / y + 1 := by positivity
  refine norm_cker_le_of hκ x k ?_
  have h3 : |τ| ≤ |x| + |x - τ| := by
    have := abs_sub_abs_le_abs_sub τ x
    have h4 : |τ - x| = |x - τ| := abs_sub_comm τ x
    linarith [abs_nonneg x]
  have h5 : (1 + R) = ((1 + R) / y) * y := by field_simp
  calc 1 + |τ| ≤ (1 + R) + |x - τ| := by linarith
    _ = ((1 + R) / y) * y + |x - τ| := by rw [← h5]
    _ ≤ ((1 + R) / y) * ‖w‖ + ‖w‖ := by
        have : ((1 + R) / y) * y ≤ ((1 + R) / y) * ‖w‖ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
    _ = ((1 + R) / y + 1) * ‖w‖ := by ring

/-- The kernel bound for `x` in a fixed compact set and `τ` far away, with an absolute
constant. -/
lemma norm_cker_le_far {R y : ℝ} (hR : 1 ≤ R) {x : ℝ} (hx : |x| ≤ R) {τ : ℝ}
    (hτ : 2 * R ≤ |τ|) (k : ℕ) : ‖cker (cpt y τ) k x‖ ≤ 4 ^ k * weight (k : ℝ) τ := by
  set w : ℂ := (x : ℂ) + cpt y τ with hwdef
  have h2 : |x - τ| ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    rwa [hwdef, add_cpt_re] at this
  have h3 : |τ| - |x| ≤ |x - τ| := by
    have := abs_sub_abs_le_abs_sub τ x
    have h4 : |τ - x| = |x - τ| := abs_sub_comm τ x
    linarith
  refine norm_cker_le_of (by norm_num : (0:ℝ) < 4) x k ?_
  have h5 : |τ| / 2 ≤ ‖w‖ := by linarith
  have h6 : (1 : ℝ) ≤ |τ| := by linarith
  linarith

lemma contDiff_cker {c : ℂ} (hc : c.im ≠ 0) (k : ℕ) : ContDiff ℝ 1 (cker c k) := by
  have hne : ∀ x : ℝ, (x : ℂ) + c ≠ 0 := by
    intro x h
    have h1 : ((x : ℂ) + c).im = 0 := by rw [h]; simp
    simp only [Complex.add_im, Complex.ofReal_im, zero_add] at h1
    exact hc h1
  have hofReal : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hbase : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ) + c) := hofReal.add contDiff_const
  exact (hbase.inv hne).pow k

lemma continuous_cker {c : ℂ} (hc : c.im ≠ 0) (k : ℕ) : Continuous (cker c k) :=
  (contDiff_cker hc k).continuous

lemma hasDerivAt_cker {c : ℂ} (hc : c.im ≠ 0) (j : ℕ) (x : ℝ) :
    HasDerivAt (cker c (j + 1)) (-((j : ℂ) + 1) * cker c (j + 2) x) x := by
  have hne : (x : ℂ) + c ≠ 0 := by
    intro h
    have h1 : ((x : ℂ) + c).im = 0 := by rw [h]; simp
    simp only [Complex.add_im, Complex.ofReal_im, zero_add] at h1
    exact hc h1
  have hb : HasDerivAt (fun t : ℝ => (t : ℂ) + c) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const c
  have hinv : HasDerivAt (fun t : ℝ => ((t : ℂ) + c)⁻¹) (-(((x : ℂ) + c)⁻¹ ^ 2)) x := by
    refine (hb.inv hne).congr_deriv ?_
    rw [inv_pow]
    field_simp
  have hpow := hinv.pow (j + 1)
  refine hpow.congr_deriv ?_
  simp only [cker, Nat.add_sub_cancel]
  push_cast
  ring

/-! ## Integration by parts in the base point -/

lemma integrable_test_mul_cker {f : ℝ → ℝ} (hf : IsTest f) {c : ℂ} (hc : c.im ≠ 0) (k : ℕ) :
    Integrable (fun x : ℝ => (f x : ℂ) * cker c k x) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (Complex.continuous_ofReal.comp hf.continuous).mul (continuous_cker hc k)
  · exact HasCompactSupport.mul_right
      (hf.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp))

lemma contDiffOne_ofReal_comp {f : ℝ → ℝ} (hf : IsTest f) :
    ContDiff ℝ 1 (fun t : ℝ => ((f t : ℝ) : ℂ)) := by
  have h := Complex.ofRealCLM.contDiff.comp (n := 1) hf.contDiffOne
  simpa [Function.comp_def] using h

lemma deriv_ofReal_comp {f : ℝ → ℝ} (hf : IsTest f) (x : ℝ) :
    deriv (fun t : ℝ => ((f t : ℝ) : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
  ((hf.contDiffOne.differentiable one_ne_zero x).hasDerivAt.ofReal_comp).deriv

/-- One step of integration by parts in the base point: a power of the kernel is traded for a
derivative of the test function. -/
theorem integral_test_mul_cker_succ {f : ℝ → ℝ} (hf : IsTest f) {c : ℂ} (hc : c.im ≠ 0) (j : ℕ) :
    ∫ x : ℝ, (f x : ℂ) * cker c (j + 2) x
      = (1 / ((j : ℂ) + 1)) * ∫ x : ℝ, ((deriv f x : ℝ) : ℂ) * cker c (j + 1) x := by
  have hFc : HasCompactSupport (fun t : ℝ => ((f t : ℝ) : ℂ)) :=
    hf.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have hibp := integral_deriv_mul_add_mul_deriv (contDiffOne_ofReal_comp hf) hFc
    (contDiff_cker hc (j + 1))
  have hcongr : ∀ x : ℝ,
      deriv (fun t : ℝ => ((f t : ℝ) : ℂ)) x * cker c (j + 1) x
          + ((f x : ℝ) : ℂ) * deriv (cker c (j + 1)) x
        = ((deriv f x : ℝ) : ℂ) * cker c (j + 1) x
          + (-((j : ℂ) + 1)) * ((f x : ℂ) * cker c (j + 2) x) := by
    intro x
    rw [deriv_ofReal_comp hf x, (hasDerivAt_cker hc j x).deriv]
    ring
  rw [integral_congr_ae (Eventually.of_forall hcongr)] at hibp
  have h1 : Integrable (fun x : ℝ => ((deriv f x : ℝ) : ℂ) * cker c (j + 1) x) :=
    integrable_test_mul_cker hf.deriv hc (j + 1)
  have h2 : Integrable (fun x : ℝ => (-((j : ℂ) + 1)) * ((f x : ℂ) * cker c (j + 2) x)) :=
    (integrable_test_mul_cker hf hc (j + 2)).const_mul _
  rw [integral_add h1 h2, integral_const_mul] at hibp
  have hj : ((j : ℂ) + 1) ≠ 0 := by
    have : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact_mod_cast Nat.succ_ne_zero j
  field_simp
  linear_combination -hibp

/-- Integration by parts in the base point, iterated: the `(j+1)`-st power of the kernel against
a test function equals the first power against the `j`-th derivative, divided by `j!`. -/
theorem integral_test_mul_cker_iterate {c : ℂ} (hc : c.im ≠ 0) (j : ℕ) :
    ∀ {f : ℝ → ℝ}, IsTest f →
      ∫ x : ℝ, (f x : ℂ) * cker c (j + 1) x
        = (1 / (j.factorial : ℂ)) * ∫ x : ℝ, ((deriv^[j] f x : ℝ) : ℂ) * cker c 1 x := by
  induction j with
  | zero => intro f hf; simp
  | succ j ih =>
    intro f hf
    have h1 := integral_test_mul_cker_succ hf hc j
    have h2 := ih hf.deriv
    have hfac : ((j.factorial : ℂ)) ≠ 0 := by
      simpa using (Nat.cast_ne_zero (R := ℂ)).2 (Nat.factorial_ne_zero j)
    have hj : ((j : ℂ) + 1) ≠ 0 := by
      have hh : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hh]
      exact_mod_cast Nat.succ_ne_zero j
    have hiter : ∀ x : ℝ, deriv^[j] (deriv f) x = deriv^[j + 1] f x := by
      intro x
      rw [Function.iterate_succ_apply]
    rw [show j + 1 + 1 = j + 2 from rfl, h1, h2]
    simp only [hiter]
    rw [Nat.factorial_succ]
    push_cast
    field_simp

/-! ## The Poisson mean and its elementary properties -/

/-- The Poisson mean `∫ ψ(x) y / ((x-τ)² + y²) dx` (an unnormalised Poisson integral: its limit
as `y ↓ 0` is `π ψ(τ)`). -/
noncomputable def poissonMean (y : ℝ) (ψ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x : ℝ, ψ x * (y / ((x - τ) ^ 2 + y ^ 2))

lemma poissonMean_eq_integral_shift {y : ℝ} (hy : 0 < y) (ψ : ℝ → ℝ) (τ : ℝ) :
    poissonMean y ψ τ = ∫ u : ℝ, ψ (τ + y * u) * (1 + u ^ 2)⁻¹ := by
  have hyne : (y : ℝ) ≠ 0 := ne_of_gt hy
  set g : ℝ → ℝ := fun v => ψ (τ + v) * (y / (v ^ 2 + y ^ 2)) with hg
  have step1 : poissonMean y ψ τ = ∫ v : ℝ, g v := by
    rw [poissonMean, ← integral_add_right_eq_self
      (fun x : ℝ => ψ x * (y / ((x - τ) ^ 2 + y ^ 2))) τ]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hg]
    rw [show v + τ - τ = v from by ring, show τ + v = v + τ from by ring]
  have step2 : ∫ u : ℝ, g (y * u) = |y⁻¹| • ∫ v : ℝ, g v := Measure.integral_comp_mul_left g y
  have step3 : ∀ u : ℝ, g (y * u) = y⁻¹ * (ψ (τ + y * u) * (1 + u ^ 2)⁻¹) := by
    intro u
    simp only [hg]
    have h1 : (y * u) ^ 2 + y ^ 2 = y ^ 2 * (1 + u ^ 2) := by ring
    have h2 : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
    rw [h1]
    field_simp
  rw [integral_congr_ae (Eventually.of_forall step3), integral_const_mul,
    abs_of_pos (inv_pos.2 hy), smul_eq_mul] at step2
  rw [step1]
  exact (mul_left_cancel₀ (inv_ne_zero hyne) step2.symm)

lemma abs_poissonMean_le {ψ : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |ψ x| ≤ C) {y : ℝ} (hy : 0 < y)
    (τ : ℝ) : |poissonMean y ψ τ| ≤ π * C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  rw [poissonMean_eq_integral_shift hy]
  have hbound : ∀ u : ℝ, ‖ψ (τ + y * u) * (1 + u ^ 2)⁻¹‖ ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + u ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  have hint : Integrable (fun u : ℝ => C * (1 + u ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  calc |∫ u : ℝ, ψ (τ + y * u) * (1 + u ^ 2)⁻¹|
      ≤ ∫ u : ℝ, C * (1 + u ^ 2)⁻¹ := by
        have := norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
        simpa using this
    _ = π * C := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

lemma continuous_poissonMean {ψ : ℝ → ℝ} (hψ : IsTest ψ) {y : ℝ} (hy : 0 < y) :
    Continuous (poissonMean y ψ) := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound
  have heq : poissonMean y ψ = fun τ => ∫ u : ℝ, ψ (τ + y * u) * (1 + u ^ 2)⁻¹ :=
    funext fun τ => poissonMean_eq_integral_shift hy ψ τ
  rw [heq]
  refine continuous_of_dominated (bound := fun u : ℝ => C * (1 + u ^ 2)⁻¹) ?_ ?_
    (integrable_inv_one_add_sq.const_mul C) ?_
  · intro τ
    refine Continuous.aestronglyMeasurable ?_
    exact (hψ.continuous.comp (by fun_prop : Continuous fun u : ℝ => τ + y * u)).mul
      ((by fun_prop : Continuous fun u : ℝ => 1 + u ^ 2).inv₀ fun u => by positivity)
  · intro τ
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + u ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  · refine Eventually.of_forall fun u => ?_
    exact (hψ.continuous.comp (by fun_prop : Continuous fun τ : ℝ => τ + y * u)).mul
      continuous_const

/-- The Poisson mean converges to `π ψ(τ)` as `y ↓ 0`. -/
theorem tendsto_poissonMean {ψ : ℝ → ℝ} (hψ : IsTest ψ) (τ : ℝ) :
    Tendsto (fun y : ℝ => poissonMean y ψ τ) (𝓝[>] (0 : ℝ)) (𝓝 (π * ψ τ)) := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound
  have hmain : Tendsto (fun y : ℝ => ∫ u : ℝ, ψ (τ + y * u) * (1 + u ^ 2)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u : ℝ, ψ τ * (1 + u ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ => C * (1 + u ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul C) ?_
    · refine Eventually.of_forall fun y => Continuous.aestronglyMeasurable ?_
      exact (hψ.continuous.comp (by fun_prop : Continuous fun u : ℝ => τ + y * u)).mul
        ((by fun_prop : Continuous fun u : ℝ => 1 + u ^ 2).inv₀ fun u => by positivity)
    · refine Eventually.of_forall fun y => Eventually.of_forall fun u => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + u ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
    · refine Eventually.of_forall fun u => ?_
      have hcont : Tendsto (fun y : ℝ => τ + y * u) (𝓝[>] (0:ℝ)) (𝓝 τ) := by
        have : Tendsto (fun y : ℝ => τ + y * u) (𝓝 (0:ℝ)) (𝓝 τ) := by
          have h0 : Continuous fun y : ℝ => τ + y * u := by fun_prop
          simpa using h0.tendsto (0 : ℝ)
        exact this.mono_left nhdsWithin_le_nhds
      exact ((hψ.continuous.tendsto τ).comp hcont).mul tendsto_const_nhds
  have hval : (∫ u : ℝ, ψ τ * (1 + u ^ 2)⁻¹) = π * ψ τ := by
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
    ring
  rw [← hval]
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (poissonMean_eq_integral_shift hy ψ τ).symm

/-! ## The kernel superposition and the Cauchy–Stieltjes transform -/

lemma cker_eq_cpow (n : ℕ) (x y τ : ℝ) :
    cker (cpt y τ) n x = (((x : ℂ) + Complex.I * (y : ℂ)) - (τ : ℂ)) ^ ((-(n : ℝ) : ℝ) : ℂ) := by
  rw [cpow_neg_natCast, cker, inv_pow]
  congr 2
  simp only [cpt]
  ring

lemma integral_cker_eq_cauchyStieltjes (n : ℕ) (μ : Measure ℝ) (x y : ℝ) :
    ∫ τ : ℝ, cker (cpt y τ) n x ∂μ
      = cauchyStieltjes (n : ℝ) μ ((x : ℂ) + Complex.I * (y : ℂ)) := by
  rw [cauchyStieltjes]
  exact integral_congr_ae (Eventually.of_forall fun τ => cker_eq_cpow n x y τ)

lemma integrable_cker_right {n : ℕ} {μ : Measure ℝ} (h : MemM (n : ℝ) μ) (x : ℝ) {y : ℝ}
    (hy : y ≠ 0) : Integrable (fun τ : ℝ => cker (cpt y τ) n x) μ := by
  have hz : ((x : ℂ) + Complex.I * (y : ℂ)).im ≠ 0 := by
    simpa using hy
  refine (integrable_cpow_sub (α := (n : ℝ)) (by positivity) h hz).congr
    (Eventually.of_forall fun τ => ?_)
  exact (cker_eq_cpow n x y τ).symm

lemma continuous_uncurry_cker {n : ℕ} {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun p : ℝ × ℝ => cker (cpt y p.2) n p.1) := by
  have hbase : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + cpt y p.2) := by
    simp only [cpt]
    fun_prop
  exact (hbase.inv₀ fun p => add_cpt_ne_zero hy p.2 p.1).pow n

/-- The superposition of the difference of the two half-plane kernels against a test function in
the base point. -/
noncomputable def kernelMean (n : ℕ) (y : ℝ) (φ : ℝ → ℝ) (τ : ℝ) : ℂ :=
  ∫ x : ℝ, (φ x : ℂ) * (cker (cpt y τ) n x - cker (cpt (-y) τ) n x)

/-- The difference of the two first-order kernels is the Poisson kernel. -/
lemma cker_one_sub {y : ℝ} (hy : y ≠ 0) (τ x : ℝ) :
    cker (cpt y τ) 1 x - cker (cpt (-y) τ) 1 x
      = -(2 * Complex.I) * ((y / ((x - τ) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  have hA : (x : ℂ) + cpt y τ ≠ 0 := add_cpt_ne_zero hy τ x
  have hB : (x : ℂ) + cpt (-y) τ ≠ 0 := add_cpt_ne_zero (neg_ne_zero.2 hy) τ x
  have hy2 : 0 < y ^ 2 := by
    rcases lt_or_gt_of_ne hy with h | h <;> nlinarith
  have hD : ((x - τ) ^ 2 + y ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_nonneg (x - τ)]
  have hDc : (((x - τ) ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
  have hprod : ((x : ℂ) + cpt y τ) * ((x : ℂ) + cpt (-y) τ)
      = (((x - τ) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
    simp only [cpt]
    push_cast
    linear_combination (-((y : ℂ)) ^ 2) * Complex.I_mul_I
  have hnum : ((x : ℂ) + cpt (-y) τ) - ((x : ℂ) + cpt y τ) = -(2 * Complex.I) * (y : ℂ) := by
    simp only [cpt]
    push_cast
    ring
  simp only [cker, pow_one]
  rw [inv_sub_inv hA hB, hprod, hnum]
  push_cast
  ring

/-- **The kernel superposition is a Poisson mean of the `(n-1)`-st derivative.** -/
theorem kernelMean_eq (m : ℕ) {y : ℝ} (hy : 0 < y) {φ : ℝ → ℝ} (hφ : IsTest φ) (τ : ℝ) :
    kernelMean (m + 1) y φ τ
      = (1 / (m.factorial : ℂ)) * (-(2 * Complex.I)) *
          ((poissonMean y (deriv^[m] φ) τ : ℝ) : ℂ) := by
  have hyne : y ≠ 0 := ne_of_gt hy
  have him : (cpt y τ).im ≠ 0 := by rw [cpt_im]; exact hyne
  have him' : (cpt (-y) τ).im ≠ 0 := by rw [cpt_im]; exact neg_ne_zero.2 hyne
  have hψ : IsTest (deriv^[m] φ) := hφ.iterate_deriv m
  have hsplit : kernelMean (m + 1) y φ τ
      = (∫ x : ℝ, (φ x : ℂ) * cker (cpt y τ) (m + 1) x)
        - ∫ x : ℝ, (φ x : ℂ) * cker (cpt (-y) τ) (m + 1) x := by
    rw [kernelMean, ← integral_sub (integrable_test_mul_cker hφ him (m + 1))
      (integrable_test_mul_cker hφ him' (m + 1))]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hsplit, integral_test_mul_cker_iterate him m hφ,
    integral_test_mul_cker_iterate him' m hφ, ← mul_sub,
    ← integral_sub (integrable_test_mul_cker hψ him 1) (integrable_test_mul_cker hψ him' 1)]
  have hpt : ∀ x : ℝ, ((deriv^[m] φ x : ℝ) : ℂ) * cker (cpt y τ) 1 x
      - ((deriv^[m] φ x : ℝ) : ℂ) * cker (cpt (-y) τ) 1 x
      = -(2 * Complex.I) * (((deriv^[m] φ x * (y / ((x - τ) ^ 2 + y ^ 2)) : ℝ)) : ℂ) := by
    intro x
    rw [← mul_sub, cker_one_sub hyne τ x]
    push_cast
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    integral_complex_ofReal, poissonMean]
  ring

/-! ## The Fubini step -/

/-- **The kernel superposition pairs equally with the two measures.**  This is the only place
where the vanishing of the transform is used, via Fubini's theorem in the base point. -/
theorem integral_kernelMean_eq {n : ℕ} {sigA sigB : Measure ℝ} (hA : MemM (n : ℝ) sigA)
    (hB : MemM (n : ℝ) sigB)
    (hC : ∀ z : ℂ, z.im ≠ 0 → cauchyStieltjes (n : ℝ) sigA z = cauchyStieltjes (n : ℝ) sigB z)
    {φ : ℝ → ℝ} (hφ : IsTest φ) {y : ℝ} (hy : 0 < y) :
    ∫ τ : ℝ, kernelMean n y φ τ ∂sigA = ∫ τ : ℝ, kernelMean n y φ τ ∂sigB := by
  have hyne : y ≠ 0 := ne_of_gt hy
  have hsfA : SigmaFinite sigA := sigmaFinite_of_memM (by positivity) hA
  have hsfB : SigmaFinite sigB := sigmaFinite_of_memM (by positivity) hB
  obtain ⟨R, hRpos, hR⟩ := exists_support_bound hφ.hasCompactSupport
  set κ : ℝ := (1 + R) / y + 1 with hκdef
  have hκpos : 0 < κ := by rw [hκdef]; positivity
  set F : ℝ → ℝ → ℂ := fun x τ =>
    (φ x : ℂ) * (cker (cpt y τ) n x - cker (cpt (-y) τ) n x) with hFdef
  have hcont : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun p : ℝ × ℝ => ((φ p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hφ.continuous.comp continuous_fst)
    have h2 : Continuous (fun p : ℝ × ℝ => cker (cpt y p.2) n p.1) :=
      continuous_uncurry_cker (n := n) hyne
    have h3 : Continuous (fun p : ℝ × ℝ => cker (cpt (-y) p.2) n p.1) :=
      continuous_uncurry_cker (n := n) (neg_ne_zero.2 hyne)
    exact h1.mul (h2.sub h3)
  have hbound : ∀ p : ℝ × ℝ, ‖Function.uncurry F p‖
      ≤ (2 * κ ^ n * |φ p.1|) * weight (n : ℝ) p.2 := by
    intro p
    by_cases hx : |p.1| ≤ R
    · have hA := norm_cker_le_near (y := y) hRpos hy hx p.2 n
      have hB : ‖cker (cpt (-y) p.2) n p.1‖ ≤ κ ^ n * weight (n : ℝ) p.2 := by
        have h1 : ‖cker (cpt (-y) p.2) n p.1‖ = ‖cker (cpt y (-p.2)) n (-p.1)‖ := by
          rw [norm_cker, norm_cker]
          congr 2
          have : ((-p.1 : ℝ) : ℂ) + cpt y (-p.2) = -(((p.1 : ℝ) : ℂ) + cpt (-y) p.2) := by
            simp only [cpt]
            push_cast
            ring
          rw [this, norm_neg]
        rw [h1]
        have h2 := norm_cker_le_near (y := y) hRpos hy (x := -p.1) (by rwa [abs_neg]) (-p.2) n
        have h3 : weight (n : ℝ) (-p.2) = weight (n : ℝ) p.2 := by
          simp [weight, abs_neg]
        rwa [h3] at h2
      have hw : 0 ≤ weight (n : ℝ) p.2 := weight_nonneg _ _
      calc ‖Function.uncurry F p‖
          = |φ p.1| * ‖cker (cpt y p.2) n p.1 - cker (cpt (-y) p.2) n p.1‖ := by
            simp only [Function.uncurry, hFdef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |φ p.1| * (κ ^ n * weight (n : ℝ) p.2 + κ ^ n * weight (n : ℝ) p.2) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact le_trans (norm_sub_le _ _) (add_le_add hA hB)
        _ = (2 * κ ^ n * |φ p.1|) * weight (n : ℝ) p.2 := by ring
    · have hφ0 : φ p.1 = 0 := hR p.1 (le_of_not_ge hx)
      simp only [Function.uncurry, hFdef, hφ0]
      simp
  have hdomφ : Integrable (fun x : ℝ => 2 * κ ^ n * |φ x|) := by
    refine ((hφ.integrable volume).abs.const_mul (2 * κ ^ n)).congr
      (Eventually.of_forall fun x => by simp)
  have hint : ∀ {μ : Measure ℝ}, SigmaFinite μ → MemM (n : ℝ) μ →
      Integrable (Function.uncurry F) (volume.prod μ) := by
    intro μ hμsf hμ
    have hprod : Integrable
        (fun p : ℝ × ℝ => (2 * κ ^ n * |φ p.1|) * weight (n : ℝ) p.2) (volume.prod μ) :=
      Integrable.mul_prod hdomφ hμ
    exact Integrable.mono' hprod hcont.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hrow : ∀ x : ℝ, ∫ τ : ℝ, F x τ ∂sigA = ∫ τ : ℝ, F x τ ∂sigB := by
    intro x
    have hz : ((x : ℂ) + Complex.I * (y : ℂ)).im ≠ 0 := by simpa using hyne
    have hz' : ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)).im ≠ 0 := by
      simpa using neg_ne_zero.2 hyne
    have hrw : ∀ μ : Measure ℝ, MemM (n : ℝ) μ → ∫ τ : ℝ, F x τ ∂μ
        = (φ x : ℂ) * (cauchyStieltjes (n : ℝ) μ ((x : ℂ) + Complex.I * (y : ℂ))
            - cauchyStieltjes (n : ℝ) μ ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ))) := by
      intro μ hμ
      rw [hFdef]
      simp only
      rw [integral_const_mul, integral_sub (integrable_cker_right hμ x hyne)
        (integrable_cker_right hμ x (neg_ne_zero.2 hyne)),
        integral_cker_eq_cauchyStieltjes, integral_cker_eq_cauchyStieltjes]
    rw [hrw sigA hA, hrw sigB hB, hC _ hz, hC _ hz']
  calc ∫ τ : ℝ, kernelMean n y φ τ ∂sigA
      = ∫ τ : ℝ, (∫ x : ℝ, F x τ) ∂sigA := by
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        simp only [hFdef, kernelMean]
    _ = ∫ x : ℝ, (∫ τ : ℝ, F x τ ∂sigA) := (integral_integral_swap (hint hsfA hA)).symm
    _ = ∫ x : ℝ, (∫ τ : ℝ, F x τ ∂sigB) := integral_congr_ae (Eventually.of_forall hrow)
    _ = ∫ τ : ℝ, (∫ x : ℝ, F x τ) ∂sigB := integral_integral_swap (hint hsfB hB)
    _ = ∫ τ : ℝ, kernelMean n y φ τ ∂sigB := by
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        simp only [hFdef, kernelMean]

/-! ## The uniform weight bound for the Poisson means -/

/-- **The Poisson means of `φ^{(n-1)}` are dominated by the order weight, uniformly for small
`y`.**  On a bounded set of `τ` this is the elementary bound by the supremum of the derivative;
far out it is the bound coming from the `n`-th power kernel, which is where the `n` moment
conditions implicit in `φ^{(n-1)}` pay off. -/
theorem exists_bound_poissonMean (m : ℕ) {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y → ∀ τ : ℝ,
      |poissonMean y (deriv^[m] φ) τ| ≤ M * weight ((m + 1 : ℕ) : ℝ) τ := by
  obtain ⟨C, hC0, hC⟩ := (hφ.iterate_deriv m).exists_bound
  obtain ⟨R₀, hR₀pos, hR₀⟩ := exists_support_bound hφ.hasCompactSupport
  set R : ℝ := max R₀ 1 with hRdef
  have hR1 : 1 ≤ R := le_max_right _ _
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1
  have hR : ∀ x : ℝ, R ≤ |x| → φ x = 0 := fun x hx =>
    hR₀ x (le_trans (le_max_left _ _) hx)
  set A : ℝ := ∫ x : ℝ, |φ x| with hAdef
  have hA0 : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
  set M₁ : ℝ := π * C * (1 + 2 * R) ^ (m + 1) with hM₁
  set M₂ : ℝ := (m.factorial : ℝ) / 2 * (2 * 4 ^ (m + 1) * A) with hM₂
  have hM₁0 : 0 ≤ M₁ := by
    rw [hM₁]
    have : (0 : ℝ) ≤ π := Real.pi_pos.le
    positivity
  have hM₂0 : 0 ≤ M₂ := by
    rw [hM₂]
    have : (0 : ℝ) ≤ (m.factorial : ℝ) := by positivity
    positivity
  refine ⟨max M₁ M₂, le_trans hM₁0 (le_max_left _ _), fun y hy τ => ?_⟩
  by_cases hτ : |τ| ≤ 2 * R
  · -- bounded range: use the supremum bound
    have h1 : |poissonMean y (deriv^[m] φ) τ| ≤ π * C := abs_poissonMean_le hC hy τ
    have h2 : ((1 + 2 * R) ^ (m + 1))⁻¹ ≤ ((1 + |τ|) ^ (m + 1))⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h3 : M₁ * weight ((m + 1 : ℕ) : ℝ) τ ≥ π * C := by
      rw [weight_natCast, hM₁]
      calc π * C = (π * C * (1 + 2 * R) ^ (m + 1)) * ((1 + 2 * R) ^ (m + 1))⁻¹ := by
            field_simp
        _ ≤ (π * C * (1 + 2 * R) ^ (m + 1)) * ((1 + |τ|) ^ (m + 1))⁻¹ := by
            refine mul_le_mul_of_nonneg_left h2 ?_
            have : (0 : ℝ) ≤ π := Real.pi_pos.le
            positivity
    refine le_trans h1 (le_trans h3 ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_nonneg _ _)
  · -- far range: use the `n`-th power kernel
    have hτ' : 2 * R ≤ |τ| := le_of_not_ge hτ
    have hyne : y ≠ 0 := ne_of_gt hy
    have him : (cpt y τ).im ≠ 0 := by rw [cpt_im]; exact hyne
    have him' : (cpt (-y) τ).im ≠ 0 := by rw [cpt_im]; exact neg_ne_zero.2 hyne
    have hkey := kernelMean_eq m hy hφ τ
    have hconst : ‖(1 / (m.factorial : ℂ)) * (-(2 * Complex.I))‖ = 2 / (m.factorial : ℝ) := by
      have h1 : ‖(-(2 * Complex.I))‖ = 2 := by
        rw [norm_neg, norm_mul, Complex.norm_I, mul_one]
        norm_num
      rw [norm_mul, h1, norm_div, norm_one, Complex.norm_natCast]
      ring
    have hnorm : ‖kernelMean (m + 1) y φ τ‖
        = (2 / (m.factorial : ℝ)) * |poissonMean y (deriv^[m] φ) τ| := by
      rw [hkey, norm_mul, hconst, Complex.norm_real, Real.norm_eq_abs]
    have hbd : ‖kernelMean (m + 1) y φ τ‖ ≤ 2 * 4 ^ (m + 1) * A * weight ((m + 1 : ℕ) : ℝ) τ := by
      have hpb : ∀ x : ℝ, ‖(φ x : ℂ) * (cker (cpt y τ) (m + 1) x - cker (cpt (-y) τ) (m + 1) x)‖
          ≤ |φ x| * (2 * 4 ^ (m + 1) * weight ((m + 1 : ℕ) : ℝ) τ) := by
        intro x
        by_cases hx : |x| ≤ R
        · have hA1 := norm_cker_le_far (y := y) hR1 hx hτ' (m + 1)
          have hB1 : ‖cker (cpt (-y) τ) (m + 1) x‖
              ≤ 4 ^ (m + 1) * weight ((m + 1 : ℕ) : ℝ) τ := by
            have h1 : ‖cker (cpt (-y) τ) (m + 1) x‖ = ‖cker (cpt y (-τ)) (m + 1) (-x)‖ := by
              rw [norm_cker, norm_cker]
              congr 2
              have h2 : ((-x : ℝ) : ℂ) + cpt y (-τ) = -(((x : ℝ) : ℂ) + cpt (-y) τ) := by
                simp only [cpt]
                push_cast
                ring
              rw [h2, norm_neg]
            rw [h1]
            have h3 := norm_cker_le_far (y := y) hR1 (x := -x) (by rwa [abs_neg])
              (τ := -τ) (by rwa [abs_neg]) (m + 1)
            have h4 : weight ((m + 1 : ℕ) : ℝ) (-τ) = weight ((m + 1 : ℕ) : ℝ) τ := by
              simp [weight, abs_neg]
            rwa [h4] at h3
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖cker (cpt y τ) (m + 1) x - cker (cpt (-y) τ) (m + 1) x‖
              ≤ 4 ^ (m + 1) * weight ((m + 1 : ℕ) : ℝ) τ
                  + 4 ^ (m + 1) * weight ((m + 1 : ℕ) : ℝ) τ :=
                le_trans (norm_sub_le _ _) (add_le_add hA1 hB1)
            _ = 2 * 4 ^ (m + 1) * weight ((m + 1 : ℕ) : ℝ) τ := by ring
        · have hφ0 : φ x = 0 := hR x (le_of_not_ge hx)
          rw [hφ0]
          simp only [Complex.ofReal_zero, zero_mul, norm_zero, abs_zero]
          have := weight_nonneg ((m + 1 : ℕ) : ℝ) τ
          positivity
      have hintb : Integrable
          (fun x : ℝ => |φ x| * (2 * 4 ^ (m + 1) * weight ((m + 1 : ℕ) : ℝ) τ)) :=
        ((hφ.integrable volume).abs.congr
          (Eventually.of_forall fun x => by simp)).mul_const _
      have h5 := norm_integral_le_of_norm_le hintb (Eventually.of_forall hpb)
      rw [kernelMean]
      refine le_trans h5 (le_of_eq ?_)
      rw [integral_mul_const, ← hAdef]
      ring
    have hstep : |poissonMean y (deriv^[m] φ) τ| ≤ M₂ * weight ((m + 1 : ℕ) : ℝ) τ := by
      rw [hnorm] at hbd
      have h7 : (0 : ℝ) < (m.factorial : ℝ) / 2 := by positivity
      have h8 := mul_le_mul_of_nonneg_left hbd h7.le
      have h9 : ((m.factorial : ℝ) / 2) * ((2 / (m.factorial : ℝ)) *
          |poissonMean y (deriv^[m] φ) τ|) = |poissonMean y (deriv^[m] φ) τ| := by
        have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
        field_simp
      rw [h9] at h8
      refine le_trans h8 (le_of_eq ?_)
      rw [hM₂]
      ring
    exact le_trans hstep (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nonneg _ _))

/-! ## Passing to the boundary -/

/-- The Poisson means converge to the measure of the test function, by dominated convergence
against the order weight. -/
theorem tendsto_integral_poissonMean (m : ℕ) {μ : Measure ℝ} (h : MemM ((m + 1 : ℕ) : ℝ) μ)
    {φ : ℝ → ℝ} (hφ : IsTest φ) :
    Tendsto (fun y : ℝ => ∫ τ : ℝ, poissonMean y (deriv^[m] φ) τ ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (π * ∫ τ : ℝ, deriv^[m] φ τ ∂μ)) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_poissonMean m hφ
  have hψ : IsTest (deriv^[m] φ) := hφ.iterate_deriv m
  have hlim : Tendsto (fun y : ℝ => ∫ τ : ℝ, poissonMean y (deriv^[m] φ) τ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ τ : ℝ, π * deriv^[m] φ τ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun τ : ℝ => M * weight ((m + 1 : ℕ) : ℝ) τ) ?_ ?_ (h.const_mul M) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (continuous_poissonMean hψ hy).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine Eventually.of_forall fun τ => ?_
      rw [Real.norm_eq_abs]
      exact hM y hy τ
    · exact Eventually.of_forall fun τ => tendsto_poissonMean hψ τ
  have hval : ∫ τ : ℝ, π * deriv^[m] φ τ ∂μ = π * ∫ τ : ℝ, deriv^[m] φ τ ∂μ :=
    integral_const_mul _ _
  rwa [hval] at hlim

/-- **The analytic core.**  If the two transforms of order `n ≥ 1` agree off the real axis, then
the two measures agree against every `(n-1)`-st derivative of a test function. -/
theorem integral_iterate_deriv_eq_of_cauchyStieltjes_eq {m : ℕ} {sigA sigB : Measure ℝ}
    (hA : MemM ((m + 1 : ℕ) : ℝ) sigA) (hB : MemM ((m + 1 : ℕ) : ℝ) sigB)
    (hC : ∀ z : ℂ, z.im ≠ 0 →
      cauchyStieltjes ((m + 1 : ℕ) : ℝ) sigA z = cauchyStieltjes ((m + 1 : ℕ) : ℝ) sigB z)
    {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∫ τ : ℝ, deriv^[m] φ τ ∂sigA = ∫ τ : ℝ, deriv^[m] φ τ ∂sigB := by
  have hcne : ((1 / (m.factorial : ℂ)) * (-(2 * Complex.I))) ≠ 0 := by
    have h1 : ((m.factorial : ℂ)) ≠ 0 := by
      simpa using (Nat.cast_ne_zero (R := ℂ)).2 (Nat.factorial_ne_zero m)
    refine mul_ne_zero (one_div_ne_zero h1) ?_
    simp [Complex.I_ne_zero]
  have key : ∀ y : ℝ, 0 < y →
      ∫ τ : ℝ, poissonMean y (deriv^[m] φ) τ ∂sigA
        = ∫ τ : ℝ, poissonMean y (deriv^[m] φ) τ ∂sigB := by
    intro y hy
    have hrw : ∀ μ : Measure ℝ, ∫ τ : ℝ, kernelMean (m + 1) y φ τ ∂μ
        = ((1 / (m.factorial : ℂ)) * (-(2 * Complex.I))) *
          ((∫ τ : ℝ, poissonMean y (deriv^[m] φ) τ ∂μ : ℝ) : ℂ) := by
      intro μ
      rw [integral_congr_ae (Eventually.of_forall fun τ => kernelMean_eq m hy hφ τ),
        integral_const_mul, integral_complex_ofReal]
    have h1 := integral_kernelMean_eq hA hB hC hφ hy
    rw [hrw sigA, hrw sigB] at h1
    have h2 := mul_left_cancel₀ hcne h1
    exact_mod_cast h2
  have hlimA := tendsto_integral_poissonMean m hA hφ
  have hlimB := tendsto_integral_poissonMean m hB hφ
  have heq : (fun y : ℝ => ∫ τ : ℝ, poissonMean y (deriv^[m] φ) τ ∂sigA)
      =ᶠ[𝓝[>] (0 : ℝ)] fun y : ℝ => ∫ τ : ℝ, poissonMean y (deriv^[m] φ) τ ∂sigB := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact key y hy
  have hπ := tendsto_nhds_unique (hlimA.congr' heq) hlimB
  have hπ0 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  exact mul_left_cancel₀ hπ0 hπ

/-! ## Polynomials from a coefficient list -/

/-- The polynomial `∑_{k<m} c_k X^k`. -/
noncomputable def coeffPoly (c : ℕ → ℝ) (m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range m, Polynomial.C (c k) * Polynomial.X ^ k

lemma coeff_coeffPoly_eq_zero (c : ℕ → ℝ) {m k : ℕ} (hk : m ≤ k) :
    (coeffPoly c m).coeff k = 0 := by
  rw [coeffPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

lemma eval_coeffPoly (c : ℕ → ℝ) (m : ℕ) (τ : ℝ) :
    (coeffPoly c m).eval τ = ∑ k ∈ Finset.range m, c k * τ ^ k := by
  rw [coeffPoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ => by simp

lemma integral_eval_coeffPoly_mul {φ : ℝ → ℝ} (hφ : IsTest φ) (c : ℕ → ℝ) (m : ℕ) :
    ∫ τ : ℝ, (coeffPoly c m).eval τ * φ τ = ∑ k ∈ Finset.range m, c k * mom k φ := by
  have h1 : ∀ τ : ℝ, (coeffPoly c m).eval τ * φ τ
      = ∑ k ∈ Finset.range m, c k * (τ ^ k * φ τ) := by
    intro τ
    rw [eval_coeffPoly, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [integral_congr_ae (Eventually.of_forall h1),
    integral_finsetSum _ fun k _ => (hφ.integrable_pow_mul k).const_mul (c k)]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; rfl

/-! ## Moment annihilation at a real order -/

/-- The number of moment conditions carried by the order `N`, namely `⌈N-1⌉`: the number of
natural `k` with `k + 1 < N`. -/
noncomputable def momentCount (N : ℝ) : ℕ := ⌈N - 1⌉₊

lemma lt_momentCount_iff (N : ℝ) (k : ℕ) : k < momentCount N ↔ (k : ℝ) + 1 < N := by
  rw [momentCount, Nat.lt_ceil]
  constructor <;> intro h <;> linarith

lemma momentCount_succ (m : ℕ) : momentCount ((m + 1 : ℕ) : ℝ) = m := by
  rw [momentCount, show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring, Nat.ceil_natCast]

/-- **Moment annihilation at order `N`.**  Two positive measures *annihilate the moment kernel of
order `N`* if they integrate to the same value every test function all of whose moments of order
`< N - 1` vanish.

This is the exact output of the Stieltjes–Perron inversion at order `N`, and it is the one
ingredient of the uniqueness theorem below that is **not** proved here at a general real order.
At an integer order `N = n` it is a theorem — `momentAnnihilator_of_cauchyStieltjes_eq` — proved
from the vanishing of the transform off the real axis by Fubini, `n - 1` integrations by parts in
the base point and a boundary limit of Poisson means.  At a non-integer order the same route
is discharged in `FractionalReduction` by one differentiation under the integral sign and a
vertical Euler–Beta ray integral, which reduce the order to the integer `⌊N⌋ + 1`.  The hypothesis
is kept here only so that the theorems of this module can be stated before that reduction is
available; see `FractionalReduction.momentAnnihilator_of_cauchyStieltjes_eq_real`. -/
def MomentAnnihilator (N : ℝ) (sigA sigB : Measure ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, IsTest ψ → (∀ k : ℕ, (k : ℝ) + 1 < N → mom k ψ = 0) →
    ∫ τ : ℝ, ψ τ ∂sigA = ∫ τ : ℝ, ψ τ ∂sigB

/-! ## The uniqueness theorem modulo polynomials -/

/-- **Stieltjes–Perron uniqueness modulo polynomials, real order.**  Let `N > 0` and let
`sigA, sigB` be positive Borel measures of the class `M⁺_N(ℝ)`, i.e. with
`∫ (1+|τ|)^{-N} dσ < ∞`.  If the pair annihilates the moment kernel of order `N`, then the
difference `sigA - sigB` *is* a polynomial of degree `< N - 1`: there is a real polynomial `P`
whose coefficients of index `k` with `k + 1 ≥ N` all vanish and which satisfies

```
∫ φ dsigA - ∫ φ dsigB = ∫ P(τ) φ(τ) dτ   for every test function φ.
```

The conclusion is the identity of `sigA - sigB` with `P · dτ` *as distributions on* `C_c^∞(ℝ)`,
which is the only sense in which the statement can be formulated inside the class `M⁺_N`: the
density `P` need not be integrable against `(1+|τ|)^{-N}`-free Lebesgue measure and a Mathlib
`MeasureTheory.SignedMeasure` is finite-valued, so neither `sigA - sigB` nor `P · dτ` is available
as a signed measure.  See the module docstring for what this phrasing does and does not cover. -/
theorem exists_polynomial_of_momentAnnihilator {N : ℝ} (hN : 0 ≤ N) {sigA sigB : Measure ℝ}
    (hA : MemM N sigA) (hB : MemM N sigB) (hann : MomentAnnihilator N sigA sigB) :
    ∃ P : Polynomial ℝ, (∀ k : ℕ, N ≤ (k : ℝ) + 1 → P.coeff k = 0) ∧
      ∀ φ : ℝ → ℝ, IsTest φ →
        (∫ τ : ℝ, φ τ ∂sigA) - ∫ τ : ℝ, φ τ ∂sigB = ∫ τ : ℝ, P.eval τ * φ τ := by
  have hlfA : IsLocallyFiniteMeasure sigA := isLocallyFiniteMeasure_of_memM hN hA
  have hlfB : IsLocallyFiniteMeasure sigB := isLocallyFiniteMeasure_of_memM hN hB
  set L : (ℝ → ℝ) → ℝ := fun φ => (∫ τ : ℝ, φ τ ∂sigA) - ∫ τ : ℝ, φ τ ∂sigB with hLdef
  have hsub : ∀ f g : ℝ → ℝ, IsTest f → IsTest g → ∀ a : ℝ,
      L (fun x => f x - a * g x) = L f - a * L g := by
    intro f g hf hg a
    have hfA := hf.integrable sigA
    have hfB := hf.integrable sigB
    have hgA := (hg.integrable sigA).const_mul a
    have hgB := (hg.integrable sigB).const_mul a
    rw [hLdef]
    simp only
    rw [integral_sub hfA hgA, integral_sub hfB hgB, integral_const_mul, integral_const_mul]
    ring
  have hker : ∀ ψ : ℝ → ℝ, IsTest ψ → (∀ k, k < momentCount N → mom k ψ = 0) → L ψ = 0 := by
    intro ψ hψ hmom
    have h1 : ∀ k : ℕ, (k : ℝ) + 1 < N → mom k ψ = 0 := fun k hk =>
      hmom k ((lt_momentCount_iff N k).mpr hk)
    rw [hLdef]
    simp only
    rw [hann ψ hψ h1, sub_self]
  obtain ⟨c, hc⟩ := exists_coeff_of_vanishing_on_moment_kernel L hsub (momentCount N) hker
  refine ⟨coeffPoly c (momentCount N), fun k hk => ?_, fun φ hφ => ?_⟩
  · refine coeff_coeffPoly_eq_zero c ?_
    by_contra hcon
    exact absurd ((lt_momentCount_iff N k).mp (by omega)) (by linarith)
  · rw [integral_eval_coeffPoly_mul hφ, ← hc φ hφ, hLdef]

/-- **Moment annihilation holds at every integer order.**  This is the analytic heart of the
module: if the two transforms of order `n = m + 1` agree off the real axis then the two measures
integrate every test function with vanishing moments of order `< m` to the same value. -/
theorem momentAnnihilator_of_cauchyStieltjes_eq {m : ℕ} {sigA sigB : Measure ℝ}
    (hA : MemM ((m + 1 : ℕ) : ℝ) sigA) (hB : MemM ((m + 1 : ℕ) : ℝ) sigB)
    (hC : ∀ z : ℂ, z.im ≠ 0 →
      cauchyStieltjes ((m + 1 : ℕ) : ℝ) sigA z = cauchyStieltjes ((m + 1 : ℕ) : ℝ) sigB z) :
    MomentAnnihilator ((m + 1 : ℕ) : ℝ) sigA sigB := by
  intro ψ hψ hmom
  have hmom' : ∀ k, k < m → mom k ψ = 0 := by
    intro k hk
    refine hmom k ?_
    have h1 : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk
    push_cast
    linarith
  obtain ⟨φ, hφ, hφd⟩ := exists_test_iterate_deriv_eq m hψ hmom'
  rw [← hφd]
  exact integral_iterate_deriv_eq_of_cauchyStieltjes_eq hA hB hC hφ

/-- **Stieltjes–Perron uniqueness modulo polynomials at an integer order, unconditionally.**
Let `n ≥ 1` be an integer and let `sigA, sigB` be positive Borel measures on `ℝ` with
`∫ (1+|τ|)^{-n} dσ < ∞`.  If

```
∫ (z - τ)^{-n} dsigA(τ) = ∫ (z - τ)^{-n} dsigB(τ)   for every z off the real axis,
```

then there is a real polynomial `P` with `deg P < n - 1` (that is, `P.coeff k = 0` whenever
`k + 1 ≥ n`) such that `∫ φ dsigA - ∫ φ dsigB = ∫ P φ` for every test function `φ`; i.e.
`sigA - sigB = P · dτ` in the sense of distributions.  No finiteness, support, mutual singularity
or absolute continuity hypothesis is imposed on either measure. -/
theorem exists_polynomial_of_cauchyStieltjes_eq_natCast {n : ℕ} (hn : 1 ≤ n)
    {sigA sigB : Measure ℝ} (hA : MemM ((n : ℕ) : ℝ) sigA) (hB : MemM ((n : ℕ) : ℝ) sigB)
    (hC : ∀ z : ℂ, z.im ≠ 0 →
      cauchyStieltjes ((n : ℕ) : ℝ) sigA z = cauchyStieltjes ((n : ℕ) : ℝ) sigB z) :
    ∃ P : Polynomial ℝ, (∀ k : ℕ, ((n : ℕ) : ℝ) ≤ (k : ℝ) + 1 → P.coeff k = 0) ∧
      ∀ φ : ℝ → ℝ, IsTest φ →
        (∫ τ : ℝ, φ τ ∂sigA) - ∫ τ : ℝ, φ τ ∂sigB = ∫ τ : ℝ, P.eval τ * φ τ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact exists_polynomial_of_momentAnnihilator (by positivity) hA hB
    (momentAnnihilator_of_cauchyStieltjes_eq hA hB hC)

/-- The degree-`0` case of the integer-order theorem: at order `1` there is no polynomial freedom
at all, and the two measures agree against every test function. -/
theorem integral_eq_of_cauchyStieltjes_eq_one {sigA sigB : Measure ℝ}
    (hA : MemM ((1 : ℕ) : ℝ) sigA) (hB : MemM ((1 : ℕ) : ℝ) sigB)
    (hC : ∀ z : ℂ, z.im ≠ 0 →
      cauchyStieltjes ((1 : ℕ) : ℝ) sigA z = cauchyStieltjes ((1 : ℕ) : ℝ) sigB z)
    {φ : ℝ → ℝ} (hφ : IsTest φ) : ∫ τ : ℝ, φ τ ∂sigA = ∫ τ : ℝ, φ τ ∂sigB := by
  have h := momentAnnihilator_of_cauchyStieltjes_eq (m := 0) hA hB hC
  refine h φ hφ fun k hk => ?_
  exfalso
  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast at hk
  linarith

/-! ## Sharpness of the degree bound -/

/-- A monomial density of degree `k` belongs to the class `M⁺_N` exactly when `k + 1 < N`; this
half is the admissible one. -/
theorem integrable_pow_mul_weight {N : ℝ} {k : ℕ} (h : (k : ℝ) + 1 < N) :
    Integrable (fun t : ℝ => |t| ^ k * weight N t) := by
  have hr : ((Module.finrank ℝ ℝ : ℕ) : ℝ) < N - (k : ℝ) := by
    simp only [Module.finrank_self, Nat.cast_one]
    linarith
  have hbase : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(N - (k : ℝ)))) :=
    integrable_one_add_norm hr
  refine Integrable.mono' hbase
    (((continuous_abs.pow k).mul (continuous_weight N)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  have h1 : (0 : ℝ) < 1 + |t| := by positivity
  have h2 : |t| ^ k ≤ (1 + |t|) ^ k := pow_le_pow_left₀ (abs_nonneg t) (by linarith) k
  have h3 : (1 + |t|) ^ k * weight N t = (1 + |t|) ^ ((k : ℝ) - N) := by
    rw [weight, ← Real.rpow_natCast (1 + |t|) k, ← Real.rpow_add h1]
    congr 1
  have h4 : (1 + ‖t‖) ^ (-(N - (k : ℝ))) = (1 + |t|) ^ ((k : ℝ) - N) := by
    rw [Real.norm_eq_abs]
    congr 1
    ring
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) k) (weight_nonneg N t)), h4,
    ← h3]
  exact mul_le_mul_of_nonneg_right h2 (weight_nonneg N t)

/-- The other half: a monomial density of degree `k` with `k + 1 ≥ N` is **not** in `M⁺_N`.  Hence
the degree bound `deg P < N - 1` of the uniqueness theorem is exactly the bound imposed by the
hypothesis on the measures, and can be neither improved nor relaxed. -/
theorem not_integrable_pow_mul_weight {N : ℝ} (hN : 0 < N) {k : ℕ} (h : N ≤ (k : ℝ) + 1) :
    ¬ Integrable (fun t : ℝ => |t| ^ k * weight N t) := by
  intro hint
  have hres : IntegrableOn (fun t : ℝ => |t| ^ k * weight N t) (Ioi (1 : ℝ)) :=
    hint.integrableOn
  have hcmp : IntegrableOn (fun t : ℝ => t ^ ((k : ℝ) - N)) (Ioi (1 : ℝ)) := by
    refine Integrable.mono' (hres.const_mul ((2 : ℝ) ^ N))
      ((by fun_prop : Measurable fun t : ℝ => t ^ ((k : ℝ) - N)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have htpos : (0 : ℝ) < t := by linarith
    have hpk : (0 : ℝ) ≤ t ^ (k : ℝ) := Real.rpow_nonneg htpos.le _
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := Real.rpow_pos_of_pos (by norm_num) N
    have hA1 : ((2 : ℝ) * t) ^ (-N) ≤ (1 + t) ^ (-N) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have hA2 : ((2 : ℝ) * t) ^ (-N) = (2 : ℝ) ^ (-N) * t ^ (-N) :=
      Real.mul_rpow (by norm_num) htpos.le
    have hA3 : (2 : ℝ) ^ N * (2 : ℝ) ^ (-N) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      simp
    have hpow : |t| ^ k = t ^ (k : ℝ) := by
      rw [abs_of_pos htpos, ← Real.rpow_natCast t k]
    have hw : weight N t = (1 + t) ^ (-N) := by
      rw [weight, abs_of_pos htpos]
    have hsplit : t ^ ((k : ℝ) - N) = t ^ (k : ℝ) * t ^ (-N) := by
      rw [← Real.rpow_add htpos]
      congr 1
    have step : (2 : ℝ) ^ N * (t ^ (k : ℝ) * (((2 : ℝ) * t) ^ (-N)))
        ≤ (2 : ℝ) ^ N * (t ^ (k : ℝ) * (1 + t) ^ (-N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 hpk) h2N.le
    have eqn : (2 : ℝ) ^ N * (t ^ (k : ℝ) * (((2 : ℝ) * t) ^ (-N))) = t ^ (k : ℝ) * t ^ (-N) := by
      rw [hA2]
      calc (2 : ℝ) ^ N * (t ^ (k : ℝ) * ((2 : ℝ) ^ (-N) * t ^ (-N)))
          = ((2 : ℝ) ^ N * (2 : ℝ) ^ (-N)) * (t ^ (k : ℝ) * t ^ (-N)) := by ring
        _ = t ^ (k : ℝ) * t ^ (-N) := by rw [hA3, one_mul]
    rw [eqn] at step
    rw [Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _), hsplit, hpow, hw]
    exact step
  rw [integrableOn_Ioi_rpow_iff one_pos] at hcmp
  linarith

end CauchyStieltjesUniversalPairs.UniquenessModuloPolynomials
