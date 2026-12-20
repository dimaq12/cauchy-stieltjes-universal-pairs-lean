/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.CornerTriangleElimination

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Construction of the corner-triangle lacunary witness

`CornerTriangleElimination` packages the lacunary witness datum into the predicate `CornerWitness`
and proves that any pair admitting a `CornerWitness` fails to be universal
(`not_universal_of_cornerWitness`).  This module constructs that witness datum **unconditionally**
on every corner triangle off the even lattice (`cornerWitness_of_corner`).

## The datum and the quantifier order

Fix a corner triangle

```
α₁ = 2m₁ - δ₁,   α₂ = 2m₂ - δ₂,   m₁, m₂ ≥ 1,   δ₁ > 0,   δ₂ ≥ 0,   δ₁ + δ₂ < 1,
```

write `N = α₁ + α₂` and `D = 2m₁ + 2m₂ - 2`, so that `N = D + 2 - (δ₁ + δ₂)`, hence
`D + 1 < N < D + 2` and `⌈N - 1⌉ = D + 1`.  Note also that `α₁ > 1` and `α₂ > 1`.  The witness is
built from the homogeneous left measure `μ₁ = |s|^{a-1} 1_{s<0} ds`, of transform
`B(a, α₁-a) z^{a-α₁}`, the bi-infinite lacunary right measure
`μ₂ = ∑_{k ∈ ℤ} λ₀^{kb} δ_{λ₀^k}`, and the `D`-th order subtracted one-atom datum
`G_a = K_a - P_a`, superposed lacunarily as

```
f(τ) = ∑_{k ∈ ℤ} λ₀^{k(a+b-1)} G_a(λ₀^{-k} τ),
```

with exponents `(a, b)` in the admissible window `D + 1 < a + b < N`, `0 < a < α₁`, `0 < b < α₂`,
non-empty because `δ₁ + δ₂ < 1`.

No uniformity in `a` near `α₁` is needed in the tail estimates: because `CornerWitness` quantifies
existentially over `(a, b, λ₀)` together, one first fixes a single `a < α₁` close enough to `α₁`
that `G_a(1) < 0` and `D + 1 - α₂ < a`, fixes `b ∈ (0, α₂)` with `D + 1 < a + b`, obtains the
small- and large-argument tail constants for that single datum `G_a`, and then chooses the
lacunary ratio `λ₀ > 1` large enough that the `k ≠ 0` geometric tails at `τ = 1` are smaller in
absolute value than `|G_a(1)| / 2`, forcing `f(1) < 0`.

## Main ingredients

* **Real-order polynomial annihilation** — `integral_monomial_cpow_eq_zero` and
  `integrable_and_integral_polynomial_cpow_eq_zero`.  For every real `N`, every `r` with
  `r + 1 < N` and every `z` off the real axis, `∫_ℝ τ^r (z-τ)^{-N} dτ = 0`, proved by the
  fundamental theorem of calculus on the whole line applied to `τ^r (z-τ)^{1-N}` and induction on
  `r`.  Since `D + 1 < N`, subtracting `P_a` leaves the order-`N` transform unchanged.
* **Closed-form subtracting polynomial and corner residue** — `cornerPolyCoeff`, `cornerPoly`,
  `tendsto_cornerPolyCoeff`, `tendsto_cornerPoly_eval_one`, `tendsto_cornerDatum_one`,
  `tendsto_cornerDatum_one_corner`, `eventually_cornerDatum_one_neg`.  Since `K_a(1) = 0`,
  `G_a(1) = -P_a(1)`, and only the `p = 0` term survives the simple pole as `a ↑ α₁`:
  `B(α₁,α₂) (α₁ - a) G_a(1) → -C(α₁ - 2, D) < 0`, giving `G_a(1) < 0` for `a` close to `α₁` from
  below.
* **Lacunary convergence, continuity, and homogeneous bound** — `summable_lacunary`,
  `lacunarySum_homogeneous`, `integrable_abs_mul_weight_of_homogeneous_bound`, together with
  global continuity of `lacunarySum` on `ℝ`, the global homogeneous bound
  `|f(τ)| ≤ M₀ |τ|^{a+b-1}`, and negativity `f(1) < 0` for sufficiently large `λ₀ > 1`.
* **Binomial remainder and two-sided tail bounds for `G_a`** — `binomRemainder`,
  `exists_abs_binomRemainder_le`, `continuous_oneAtomKernel`, `continuous_cornerDatum`,
  `cornerDatum_zero`, `exists_abs_cornerDatum_large` (`|G_a(x)| ≤ C |x|^D` for `|x| ≥ 1`), and
  `exists_abs_cornerDatum_small` (`|G_a(x)| ≤ C |x|^{a+α₂-1}` for `|x| ≤ 1`, where the true
  small-argument exponent `θ = a + α₂ - 1 ∈ (D, D + 1)` exceeds `a + b - 1` by `α₂ - b > 0`).
* **Transform identity and witness assembly** — `integrable_and_integral_oneAtomKernel_cpow_sub`,
  `integrable_and_integral_cornerDatum_cpow_sub`, `memM_lacunaryRightMeasure`,
  `cauchyStieltjes_lacunaryRightMeasure`, and `cornerWitness_of_corner`.
-/

namespace CauchyStieltjesUniversalPairs.CornerWitnessConstruction

open Real MeasureTheory Set Filter Topology

open CauchyStieltjesUniversalPairs.SignClassification

open CauchyStieltjesUniversalPairs.BetaKernel

open CauchyStieltjesUniversalPairs.PositivityBelowOne

open CauchyStieltjesUniversalPairs.PowerLawExclusion

open CauchyStieltjesUniversalPairs.CornerTriangleElimination

/-! ## Real-order polynomial annihilation by the fundamental theorem of calculus -/

section Annihilation

variable {z : ℂ}

/-- The derivative, in the real variable, of `τ ↦ (z - τ)^c` for a complex exponent `c`, at a
base point off the real axis, where `z - τ` never meets the branch cut. -/
lemma hasDerivAt_cpow_sub_ofReal (hz : z.im ≠ 0) (c : ℂ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => (z - (t : ℂ)) ^ c) (-(c * (z - (τ : ℂ)) ^ (c - 1))) τ := by
  have h1 : HasDerivAt (fun w : ℂ => z - w) (-1) (τ : ℂ) := by
    simpa using (hasDerivAt_id (τ : ℂ)).const_sub z
  have h2 : HasDerivAt (fun w : ℂ => (z - w) ^ c)
      (c * (z - (τ : ℂ)) ^ (c - 1) * (-1)) (τ : ℂ) :=
    h1.cpow_const (c := c) (mem_slitPlane_sub hz τ)
  have h3 := h2.comp_ofReal
  convert h3 using 1
  ring

/-- The derivative, in the real variable, of the monomial `τ ↦ τ^r` read in `ℂ`. -/
lemma hasDerivAt_ofReal_pow (r : ℕ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ r) ((r : ℂ) * (τ : ℂ) ^ (r - 1)) τ := by
  have h0 := (hasDerivAt_pow r τ).ofReal_comp
  have he : ∀ y : ℝ, ((y ^ r : ℝ) : ℂ) = (y : ℂ) ^ r := fun y => by push_cast; ring
  simp only [he] at h0
  convert h0 using 1
  push_cast
  ring

/-- The derivative, in the real variable, of the primitive `τ^r (z-τ)^{1-N}`. -/
lemma hasDerivAt_monomial_primitive (hz : z.im ≠ 0) (N : ℝ) (r : ℕ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ r * (z - (t : ℂ)) ^ (((1 - N : ℝ)) : ℂ))
      ((r : ℂ) * ((τ : ℂ) ^ (r - 1) * (z - (τ : ℂ)) ^ (((1 - N : ℝ)) : ℂ))
        + ((N : ℂ) - 1) * ((τ : ℂ) ^ r * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ))) τ := by
  have hmon := hasDerivAt_ofReal_pow r τ
  have hker := hasDerivAt_cpow_sub_ofReal hz (((1 - N : ℝ)) : ℂ) τ
  have hprod : HasDerivAt (fun t : ℝ => (t : ℂ) ^ r * (z - (t : ℂ)) ^ (((1 - N : ℝ)) : ℂ))
      ((r : ℂ) * (τ : ℂ) ^ (r - 1) * (z - (τ : ℂ)) ^ (((1 - N : ℝ)) : ℂ)
        + (τ : ℂ) ^ r * -((((1 - N : ℝ)) : ℂ) * (z - (τ : ℂ)) ^ ((((1 - N : ℝ)) : ℂ) - 1))) τ :=
    hmon.mul hker
  convert hprod using 1
  have hexp : ((((1 - N : ℝ)) : ℂ) - 1) = ((-N : ℝ) : ℂ) := by push_cast; ring
  rw [hexp]
  push_cast
  ring

/-- `‖τ^r (z-τ)^{-β}‖ ≤ κ(z)^β |τ|^r (1+|τ|)^{-β}`. -/
lemma norm_monomial_cpow_le {β : ℝ} (hβ : 0 ≤ β) (hz : z.im ≠ 0) (r : ℕ) (τ : ℝ) :
    ‖(τ : ℂ) ^ r * (z - (τ : ℂ)) ^ ((-β : ℝ) : ℂ)‖
      ≤ kappa z ^ β * (|τ| ^ ((r : ℝ) + 1 - 1) * weight β τ) := by
  have hpow : ‖((τ : ℂ)) ^ r‖ = |τ| ^ ((r : ℝ) + 1 - 1) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show ((r : ℝ) + 1 - 1) = (r : ℝ) from by ring, Real.rpow_natCast]
  rw [norm_mul, hpow]
  have hk := norm_cpow_sub_le hβ hz τ
  have hnn : (0 : ℝ) ≤ |τ| ^ ((r : ℝ) + 1 - 1) := Real.rpow_nonneg (abs_nonneg τ) _
  calc |τ| ^ ((r : ℝ) + 1 - 1) * ‖(z - (τ : ℂ)) ^ ((-β : ℝ) : ℂ)‖
      ≤ |τ| ^ ((r : ℝ) + 1 - 1) * (kappa z ^ β * weight β τ) :=
        mul_le_mul_of_nonneg_left hk hnn
    _ = kappa z ^ β * (|τ| ^ ((r : ℝ) + 1 - 1) * weight β τ) := by ring

/-- Absolute convergence of `∫_ℝ τ^r (z-τ)^{-β} dτ` whenever `r + 1 < β`. -/
lemma integrable_monomial_cpow {β : ℝ} (hz : z.im ≠ 0) {r : ℕ} (hr : (r : ℝ) + 1 < β) :
    Integrable (fun τ : ℝ => (τ : ℂ) ^ r * (z - (τ : ℂ)) ^ ((-β : ℝ) : ℂ)) := by
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hβ : (0 : ℝ) ≤ β := by linarith
  have hbase := (integrable_abs_rpow_mul_weight hr0 hr).const_mul (kappa z ^ β)
  refine hbase.mono' ?_ (Eventually.of_forall fun τ => ?_)
  · exact ((Complex.continuous_ofReal.pow r).mul
      (continuous_cpow_sub hz _)).aestronglyMeasurable
  · exact norm_monomial_cpow_le hβ hz r τ

/-- The primitive `τ^r (z-τ)^{1-N}` tends to `0` along any filter on which `1 + |τ| → ∞`,
provided `r + 1 < N`. -/
lemma tendsto_monomial_primitive {N : ℝ} (hz : z.im ≠ 0) {r : ℕ} (hr : (r : ℝ) + 1 < N)
    {l : Filter ℝ} (hl : Tendsto (fun τ : ℝ => 1 + |τ|) l atTop) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ r * (z - (t : ℂ)) ^ (((1 - N : ℝ)) : ℂ)) l (𝓝 0) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hN1 : (0 : ℝ) ≤ N - 1 := by linarith
  have hkey : ∀ τ : ℝ, ‖(τ : ℂ) ^ r * (z - (τ : ℂ)) ^ (((1 - N : ℝ)) : ℂ)‖
      ≤ kappa z ^ (N - 1) * (1 + |τ|) ^ ((r : ℝ) + 1 - N) := by
    intro τ
    have hrw : (((1 - N : ℝ)) : ℂ) = ((-(N - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hrw]
    refine (norm_monomial_cpow_le hN1 hz r τ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (kappa_pos z).le _)
    have hbase : (0 : ℝ) < 1 + |τ| := by positivity
    have habs : |τ| ^ ((r : ℝ) + 1 - 1) ≤ (1 + |τ|) ^ ((r : ℝ) + 1 - 1) :=
      Real.rpow_le_rpow (abs_nonneg τ) (by linarith) (by linarith)
    have hw : weight (N - 1) τ = (1 + |τ|) ^ (-(N - 1)) := rfl
    have hadd : (1 + |τ|) ^ ((r : ℝ) + 1 - 1) * (1 + |τ|) ^ (-(N - 1))
        = (1 + |τ|) ^ ((r : ℝ) + 1 - N) := by
      rw [← Real.rpow_add hbase]
      congr 1
      ring
    rw [hw, ← hadd]
    exact mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hbase.le _)
  refine squeeze_zero_norm' (Eventually.of_forall hkey) ?_
  have hgo : Tendsto (fun x : ℝ => x ^ (-(N - ((r : ℝ) + 1)))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hcomp : Tendsto (fun τ : ℝ => (1 + |τ|) ^ (-(N - ((r : ℝ) + 1)))) l (𝓝 0) :=
    hgo.comp hl
  have hrw : ∀ τ : ℝ, (1 + |τ|) ^ (-(N - ((r : ℝ) + 1))) = (1 + |τ|) ^ ((r : ℝ) + 1 - N) := by
    intro τ
    congr 1
    ring
  simp only [hrw] at hcomp
  simpa using hcomp.const_mul (kappa z ^ (N - 1))

lemma tendsto_one_add_abs_atTop : Tendsto (fun τ : ℝ => 1 + |τ|) atTop atTop :=
  tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop

lemma tendsto_one_add_abs_atBot : Tendsto (fun τ : ℝ => 1 + |τ|) atBot atTop :=
  tendsto_atTop_add_const_left _ 1 tendsto_abs_atBot_atTop

/-- **Real-order monomial annihilation.**  For every real order `N`, every natural `r` with
`r + 1 < N`, and every `z` off the real axis, `∫_ℝ τ^r (z - τ)^{-N} dτ = 0`.

The proof is the fundamental theorem of calculus on the whole line applied to the primitive
`τ^r (z-τ)^{1-N}`, whose two boundary values vanish because `r + 1 - N < 0`, together with an
induction on `r` which lowers the order from `N` to `N - 1`.  No differentiation under any
integral sign and no distribution theory is involved. -/
theorem integral_monomial_cpow_eq_zero :
    ∀ (r : ℕ) (N : ℝ), (r : ℝ) + 1 < N → ∀ z : ℂ, z.im ≠ 0 →
      ∫ τ : ℝ, (τ : ℂ) ^ r * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ) = 0 := by
  intro r
  induction r with
  | zero =>
      intro N hN z hz
      have hN0 : (0 : ℝ) + 1 < N := by exact_mod_cast hN
      have hN1 : (1 : ℝ) < N := by linarith
      have hderiv : ∀ τ : ℝ,
          HasDerivAt (fun t : ℝ => (t : ℂ) ^ (0 : ℕ) * (z - (t : ℂ)) ^ (((1 - N : ℝ)) : ℂ))
            (((N : ℂ) - 1) * ((τ : ℂ) ^ (0 : ℕ) * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ))) τ := by
        intro τ
        simpa using hasDerivAt_monomial_primitive hz N 0 τ
      have hint : Integrable (fun τ : ℝ =>
          ((N : ℂ) - 1) * ((τ : ℂ) ^ (0 : ℕ) * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ))) :=
        (integrable_monomial_cpow hz (r := 0) hN0).const_mul _
      have hbot := tendsto_monomial_primitive (N := N) hz (r := 0) hN0
        tendsto_one_add_abs_atBot
      have htop := tendsto_monomial_primitive (N := N) hz (r := 0) hN0
        tendsto_one_add_abs_atTop
      have hFTC := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
      rw [sub_zero, integral_const_mul] at hFTC
      have hne : ((N : ℂ) - 1) ≠ 0 := by
        intro h
        have h2 : ((N : ℝ) : ℂ) = 1 := by linear_combination h
        have h3 : (N : ℝ) = 1 := by exact_mod_cast h2
        rw [h3] at hN1
        exact lt_irrefl _ hN1
      rcases mul_eq_zero.1 hFTC with h | h
      · exact absurd h hne
      · simpa using h
  | succ s ih =>
      intro N hN z hz
      have hsucc : ((s + 1 : ℕ) : ℝ) + 1 < N := hN
      have hsR : (s : ℝ) + 1 + 1 < N := by push_cast at hsucc; linarith
      have hsN : (s : ℝ) + 1 < N - 1 := by linarith
      have hN1 : (1 : ℝ) < N := by
        have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        linarith
      have hderiv := hasDerivAt_monomial_primitive hz N (s + 1)
      have hcast : ((1 - N : ℝ) : ℂ) = ((-(N - 1) : ℝ) : ℂ) := by push_cast; ring
      have hA : Integrable (fun τ : ℝ =>
          (((s + 1 : ℕ)) : ℂ) *
            ((τ : ℂ) ^ ((s + 1) - 1) * (z - (τ : ℂ)) ^ (((1 - N : ℝ)) : ℂ))) := by
        rw [funext fun τ : ℝ => congrArg (fun w : ℂ =>
          (((s + 1 : ℕ)) : ℂ) * ((τ : ℂ) ^ ((s + 1) - 1) * w)) (congrArg
            (fun c : ℂ => (z - (τ : ℂ)) ^ c) hcast)]
        simpa [Nat.add_sub_cancel] using
          (integrable_monomial_cpow (β := N - 1) hz (r := s) hsN).const_mul
            (((s + 1 : ℕ)) : ℂ)
      have hB : Integrable (fun τ : ℝ =>
          ((N : ℂ) - 1) * ((τ : ℂ) ^ (s + 1) * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ))) :=
        (integrable_monomial_cpow hz (r := s + 1) hsucc).const_mul _
      have hint := hA.add hB
      have hbot := tendsto_monomial_primitive (N := N) hz (r := s + 1) hsucc
        tendsto_one_add_abs_atBot
      have htop := tendsto_monomial_primitive (N := N) hz (r := s + 1) hsucc
        tendsto_one_add_abs_atTop
      have hFTC := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
      rw [sub_zero, integral_add hA hB, integral_const_mul, integral_const_mul] at hFTC
      have hIH : ∫ τ : ℝ, (τ : ℂ) ^ s * (z - (τ : ℂ)) ^ ((-(N - 1) : ℝ) : ℂ) = 0 :=
        ih (N - 1) hsN z hz
      have hrw : ∀ τ : ℝ, (τ : ℂ) ^ ((s + 1) - 1) * (z - (τ : ℂ)) ^ (((1 - N : ℝ)) : ℂ)
          = (τ : ℂ) ^ s * (z - (τ : ℂ)) ^ ((-(N - 1) : ℝ) : ℂ) := by
        intro τ
        rw [hcast, Nat.add_sub_cancel]
      simp only [hrw] at hFTC
      rw [hIH, mul_zero, zero_add] at hFTC
      have hne : ((N : ℂ) - 1) ≠ 0 := by
        intro h
        have h2 : ((N : ℝ) : ℂ) = 1 := by linear_combination h
        have h3 : (N : ℝ) = 1 := by exact_mod_cast h2
        rw [h3] at hN1
        exact lt_irrefl _ hN1
      rcases mul_eq_zero.1 hFTC with h | h
      · exact absurd h hne
      · exact h

/-- **Real-order polynomial annihilation.**  A real polynomial every one of whose surviving
monomials has degree `k` with `k + 1 < N` is annihilated by the kernel `(z-τ)^{-N}`, the integral
being absolutely convergent.  The degree condition is stated through the coefficients rather than
through `natDegree`, so that the zero polynomial is covered. -/
theorem integrable_and_integral_polynomial_cpow_eq_zero {N : ℝ} (hz : z.im ≠ 0)
    (P : Polynomial ℝ) (hdeg : ∀ k : ℕ, P.coeff k ≠ 0 → (k : ℝ) + 1 < N) :
    Integrable (fun τ : ℝ => ((Polynomial.eval τ P : ℝ) : ℂ) * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ))
      ∧ ∫ τ : ℝ, ((Polynomial.eval τ P : ℝ) : ℂ) * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ) = 0 := by
  classical
  set f : ℕ → ℝ → ℂ := fun k τ =>
    ((P.coeff k : ℝ) : ℂ) * ((τ : ℂ) ^ k * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)) with hfdef
  have hsplit : ∀ τ : ℝ, ((Polynomial.eval τ P : ℝ) : ℂ) * (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)
      = ∑ k ∈ Finset.range (P.natDegree + 1), f k τ := by
    intro τ
    rw [Polynomial.eval_eq_sum_range, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hfdef, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      Integrable (f k) ∧ ∫ τ : ℝ, f k τ = 0 := by
    intro k _
    by_cases hc : P.coeff k = 0
    · have hz0 : f k = fun _ : ℝ => (0 : ℂ) := by
        funext τ
        simp only [hfdef, hc]
        simp
      rw [hz0]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    · have hk := hdeg k hc
      refine ⟨(integrable_monomial_cpow hz hk).const_mul _, ?_⟩
      simp only [hfdef]
      rw [integral_const_mul, integral_monomial_cpow_eq_zero k N hk z hz, mul_zero]
  refine ⟨?_, ?_⟩
  · exact (integrable_finsetSum _ fun k hk => (hterm k hk).1).congr
      (Eventually.of_forall fun τ => (hsplit τ).symm)
  · rw [integral_congr_ae (Eventually.of_forall hsplit),
      integral_finsetSum _ fun k hk => (hterm k hk).1]
    exact Finset.sum_eq_zero fun k hk => (hterm k hk).2

end Annihilation

/-! ## The subtracting polynomial in closed form -/

/-- The **closed-form coefficients of the subtracting polynomial** `P_a`.  Not a single derivative
occurs: each coefficient is a finite alternating combination of generalised binomial coefficients
against one Euler Beta value,

`c_j(a) = B(α₁,α₂)^{-1} ∑_{p ≤ j} C(α₂-1, p) (-1)^{j-p} C(α₁-1, j-p) B(a+α₂-1-p, α₁-a+p)`. -/
noncomputable def cornerPolyCoeff (α₁ α₂ a : ℝ) (j : ℕ) : ℝ :=
  (eulerBeta α₁ α₂)⁻¹ * ∑ p ∈ Finset.range (j + 1),
    gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) *
      eulerBeta (a + α₂ - 1 - p) (α₁ - a + p)

/-- The **subtracting polynomial** `P_a(x) = ∑_{j ≤ D} c_j(a) x^j`, defined algebraically. -/
noncomputable def cornerPoly (α₁ α₂ a : ℝ) (D : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (D + 1), Polynomial.C (cornerPolyCoeff α₁ α₂ a j) * Polynomial.X ^ j

/-- Every coefficient of `P_a` above the degree `D` vanishes.  Stated through coefficients rather
than through `natDegree`, which degenerates at the zero polynomial. -/
lemma cornerPoly_coeff_eq_zero (α₁ α₂ a : ℝ) {D k : ℕ} (hk : D < k) :
    (cornerPoly α₁ α₂ a D).coeff k = 0 := by
  rw [cornerPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j < D + 1 := Finset.mem_range.1 hj
  have hne : ¬ (k = j) := by omega
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    show (if k = j then (1 : ℝ) else 0) = 0 from by simp [hne], mul_zero]

lemma eval_cornerPoly (α₁ α₂ a : ℝ) (D : ℕ) (x : ℝ) :
    Polynomial.eval x (cornerPoly α₁ α₂ a D)
      = ∑ j ∈ Finset.range (D + 1), cornerPolyCoeff α₁ α₂ a j * x ^ j := by
  rw [cornerPoly, Polynomial.eval_finsetSum]
  simp

lemma eval_cornerPoly_one (α₁ α₂ a : ℝ) (D : ℕ) :
    Polynomial.eval 1 (cornerPoly α₁ α₂ a D)
      = ∑ j ∈ Finset.range (D + 1), cornerPolyCoeff α₁ α₂ a j := by
  rw [eval_cornerPoly]
  exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]

/-! ## The pole at the distinguished point -/

lemma continuousAt_Gamma {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x := by
  refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt
  have hm : -(m : ℝ) ≤ 0 := neg_nonpos.2 (Nat.cast_nonneg m)
  intro h
  rw [h] at hx
  linarith

/-- The pole factor in Gamma form, valid for `a` close enough to `α₁` from below. -/
lemma eventually_sub_mul_eulerBeta_eq {α₁ α₂ : ℝ} (p : ℕ) (hp : (p : ℝ) < α₁ + α₂ - 1) :
    ∀ᶠ a in nhdsWithin α₁ (Iio α₁),
      (α₁ - a) * eulerBeta (a + α₂ - 1 - p) (α₁ - a + p)
        = Real.Gamma (a + α₂ - 1 - p) * ((α₁ - a) * Real.Gamma (α₁ - a + p))
            / Real.Gamma (α₁ + α₂ - 1) := by
  have hcf : Continuous (fun a : ℝ => a + α₂ - 1 - (p : ℝ)) :=
    ((continuous_id.add continuous_const).sub continuous_const).sub continuous_const
  have hcont : Tendsto (fun a : ℝ => a + α₂ - 1 - (p : ℝ)) (nhdsWithin α₁ (Iio α₁))
      (𝓝 (α₁ + α₂ - 1 - (p : ℝ))) :=
    Tendsto.mono_left (hcf.tendsto α₁) nhdsWithin_le_nhds
  have h1 : ∀ᶠ a in nhdsWithin α₁ (Iio α₁), 0 < a + α₂ - 1 - (p : ℝ) :=
    hcont.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ a in nhdsWithin α₁ (Iio α₁), a ∈ Iio α₁ := eventually_mem_nhdsWithin
  filter_upwards [h1, h2] with a ha hlt
  have hlt' : a < α₁ := hlt
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hv : 0 < α₁ - a + (p : ℝ) := by linarith
  rw [eulerBeta_eq_gamma_div ha hv,
    show (a + α₂ - 1 - (p : ℝ)) + (α₁ - a + (p : ℝ)) = α₁ + α₂ - 1 from by ring]
  ring

/-- The pole factor at `p = 0`: `(α₁ - a) B(a + α₂ - 1, α₁ - a) → 1`. -/
lemma tendsto_sub_mul_eulerBeta_zero {α₁ α₂ : ℝ} (hp : (0 : ℝ) < α₁ + α₂ - 1) :
    Tendsto (fun a : ℝ =>
        (α₁ - a) * eulerBeta (a + α₂ - 1 - ((0 : ℕ) : ℝ)) (α₁ - a + ((0 : ℕ) : ℝ)))
      (nhdsWithin α₁ (Iio α₁)) (𝓝 1) := by
  have hGne : Real.Gamma (α₁ + α₂ - 1) ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have heq := eventually_sub_mul_eulerBeta_eq (α₁ := α₁) (α₂ := α₂) 0 (by simpa using hp)
  refine Tendsto.congr' (by filter_upwards [heq] with a ha using ha.symm) ?_
  have hA : Tendsto (fun a : ℝ => Real.Gamma (a + α₂ - 1 - ((0 : ℕ) : ℝ)))
      (nhdsWithin α₁ (Iio α₁)) (𝓝 (Real.Gamma (α₁ + α₂ - 1))) := by
    have hinner : Tendsto (fun a : ℝ => a + α₂ - 1 - ((0 : ℕ) : ℝ))
        (nhdsWithin α₁ (Iio α₁)) (𝓝 (α₁ + α₂ - 1)) := by
      have hcf : Continuous (fun a : ℝ => a + α₂ - 1 - ((0 : ℕ) : ℝ)) :=
        ((continuous_id.add continuous_const).sub continuous_const).sub continuous_const
      simpa using Tendsto.mono_left (hcf.tendsto α₁) nhdsWithin_le_nhds
    exact (continuousAt_Gamma hp).tendsto.comp hinner
  have hB : Tendsto (fun a : ℝ => (α₁ - a) * Real.Gamma (α₁ - a + ((0 : ℕ) : ℝ)))
      (nhdsWithin α₁ (Iio α₁)) (𝓝 1) := by
    have hmem : ∀ᶠ a in nhdsWithin α₁ (Iio α₁), a ∈ Iio α₁ := eventually_mem_nhdsWithin
    have hrw : ∀ᶠ a in nhdsWithin α₁ (Iio α₁),
        (α₁ - a) * Real.Gamma (α₁ - a + ((0 : ℕ) : ℝ)) = Real.Gamma (α₁ - a + 1) := by
      filter_upwards [hmem] with a ha
      have ha' : a < α₁ := ha
      have hne : α₁ - a ≠ 0 := by intro h; rw [sub_eq_zero] at h; exact absurd h.symm ha'.ne
      rw [Nat.cast_zero, add_zero, Real.Gamma_add_one hne]
    refine Tendsto.congr' (by filter_upwards [hrw] with a ha using ha.symm) ?_
    have hinner : Tendsto (fun a : ℝ => α₁ - a + 1) (nhdsWithin α₁ (Iio α₁)) (𝓝 1) := by
      have hcf : Continuous (fun a : ℝ => α₁ - a + 1) :=
        (continuous_const.sub continuous_id).add continuous_const
      simpa using Tendsto.mono_left (hcf.tendsto α₁) nhdsWithin_le_nhds
    have := (continuousAt_Gamma (x := 1) one_pos).tendsto.comp hinner
    simpa [Function.comp_def, Real.Gamma_one] using this
  have hfinal := (hA.mul hB).div_const (Real.Gamma (α₁ + α₂ - 1))
  rw [mul_one, div_self hGne] at hfinal
  exact hfinal

/-- The pole factor at `p ≥ 1` tends to `0`: the simple pole is carried by `p = 0` alone. -/
lemma tendsto_sub_mul_eulerBeta_of_pos {α₁ α₂ : ℝ} {p : ℕ} (hp0 : 0 < p)
    (hp : (p : ℝ) < α₁ + α₂ - 1) :
    Tendsto (fun a : ℝ => (α₁ - a) * eulerBeta (a + α₂ - 1 - p) (α₁ - a + p))
      (nhdsWithin α₁ (Iio α₁)) (𝓝 0) := by
  have hp0' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hpos : (0 : ℝ) < α₁ + α₂ - 1 - (p : ℝ) := by linarith
  have heq := eventually_sub_mul_eulerBeta_eq (α₁ := α₁) (α₂ := α₂) p hp
  refine Tendsto.congr' (by filter_upwards [heq] with a ha using ha.symm) ?_
  have hA : Tendsto (fun a : ℝ => Real.Gamma (a + α₂ - 1 - (p : ℝ)))
      (nhdsWithin α₁ (Iio α₁)) (𝓝 (Real.Gamma (α₁ + α₂ - 1 - (p : ℝ)))) := by
    have hcf : Continuous (fun a : ℝ => a + α₂ - 1 - (p : ℝ)) :=
      ((continuous_id.add continuous_const).sub continuous_const).sub continuous_const
    have hinner : Tendsto (fun a : ℝ => a + α₂ - 1 - (p : ℝ))
        (nhdsWithin α₁ (Iio α₁)) (𝓝 (α₁ + α₂ - 1 - (p : ℝ))) :=
      Tendsto.mono_left (hcf.tendsto α₁) nhdsWithin_le_nhds
    exact (continuousAt_Gamma hpos).tendsto.comp hinner
  have hB : Tendsto (fun a : ℝ => (α₁ - a) * Real.Gamma (α₁ - a + (p : ℝ)))
      (nhdsWithin α₁ (Iio α₁)) (𝓝 (0 * Real.Gamma (0 + (p : ℝ)))) := by
    have h1 : Tendsto (fun a : ℝ => α₁ - a) (nhdsWithin α₁ (Iio α₁)) (𝓝 0) := by
      have hcf : Continuous (fun a : ℝ => α₁ - a) := continuous_const.sub continuous_id
      simpa using Tendsto.mono_left (hcf.tendsto α₁) nhdsWithin_le_nhds
    have h2 : Tendsto (fun a : ℝ => Real.Gamma (α₁ - a + (p : ℝ)))
        (nhdsWithin α₁ (Iio α₁)) (𝓝 (Real.Gamma (0 + (p : ℝ)))) := by
      have hinner : Tendsto (fun a : ℝ => α₁ - a + (p : ℝ)) (nhdsWithin α₁ (Iio α₁))
          (𝓝 (0 + (p : ℝ))) := by
        have := h1.add (tendsto_const_nhds (x := ((p : ℝ))) (f := nhdsWithin α₁ (Iio α₁)))
        simpa using this
      exact (continuousAt_Gamma (by simpa using hp0')).tendsto.comp hinner
    exact h1.mul h2
  rw [zero_mul] at hB
  have hfinal := (hA.mul hB).div_const (Real.Gamma (α₁ + α₂ - 1))
  simpa using hfinal

/-- **The residue of a single coefficient.**  `B(α₁,α₂) (α₁ - a) c_j(a) → (-1)^j C(α₁ - 1, j)` as
`a ↑ α₁`: only the term `p = 0` of the closed form survives the simple pole. -/
theorem tendsto_cornerPolyCoeff {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) {D : ℕ}
    (hD : (D : ℝ) + 1 < α₁ + α₂) {j : ℕ} (hj : j ≤ D) :
    Tendsto (fun a : ℝ => eulerBeta α₁ α₂ * ((α₁ - a) * cornerPolyCoeff α₁ α₂ a j))
      (nhdsWithin α₁ (Iio α₁)) (𝓝 ((-1 : ℝ) ^ j * gbinom (α₁ - 1) j)) := by
  classical
  have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos h₁ h₂
  have hDR : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hrw : ∀ a : ℝ, eulerBeta α₁ α₂ * ((α₁ - a) * cornerPolyCoeff α₁ α₂ a j)
      = ∑ p ∈ Finset.range (j + 1),
        (gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p)) *
          ((α₁ - a) * eulerBeta (a + α₂ - 1 - p) (α₁ - a + p)) := by
    intro a
    simp only [cornerPolyCoeff]
    rw [show ∀ T : ℝ, eulerBeta α₁ α₂ * ((α₁ - a) * ((eulerBeta α₁ α₂)⁻¹ * T))
          = (α₁ - a) * T from fun T => by field_simp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [hrw]
  have hlim : ∀ p ∈ Finset.range (j + 1),
      Tendsto (fun a : ℝ =>
          (gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p)) *
            ((α₁ - a) * eulerBeta (a + α₂ - 1 - p) (α₁ - a + p)))
        (nhdsWithin α₁ (Iio α₁))
        (𝓝 (if p = 0 then (-1 : ℝ) ^ j * gbinom (α₁ - 1) j else 0)) := by
    intro p hpmem
    have hpj : p ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hpmem)
    have hpD : (p : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans hpj hj
    have hpbound : (p : ℝ) < α₁ + α₂ - 1 := by linarith
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · subst hp0
      rw [show (if (0 : ℕ) = 0 then (-1 : ℝ) ^ j * gbinom (α₁ - 1) j else 0)
            = (-1 : ℝ) ^ j * gbinom (α₁ - 1) j from by simp]
      have h := (tendsto_sub_mul_eulerBeta_zero (α₁ := α₁) (α₂ := α₂)
        (by simpa using hpbound)).const_mul
          (gbinom (α₂ - 1) 0 * (-1 : ℝ) ^ (j - 0) * gbinom (α₁ - 1) (j - 0))
      simpa using h
    · rw [show (if p = 0 then (-1 : ℝ) ^ j * gbinom (α₁ - 1) j else 0) = 0 from by
            simp [hp0.ne']]
      have h := (tendsto_sub_mul_eulerBeta_of_pos hp0 hpbound).const_mul
        (gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p))
      simpa using h
  have hsum := tendsto_finsetSum _ hlim
  have hval : ∑ p ∈ Finset.range (j + 1),
      (if p = 0 then (-1 : ℝ) ^ j * gbinom (α₁ - 1) j else 0)
        = (-1 : ℝ) ^ j * gbinom (α₁ - 1) j := by
    rw [Finset.sum_eq_single (0 : ℕ) (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos j)) h)]
    simp
  rwa [hval] at hsum

/-- **The pole limit at the distinguished point.**  Since the unsubtracted one-atom kernel
vanishes at `x = 1` (the factor `(1-x)^{α₁-1}` with `α₁ > 1`), the value of the subtracted datum
there is `-P_a(1)`, and

`B(α₁,α₂) (α₁ - a) (-P_a(1)) → -(-1)^D C(α₁ - 2, D)`

as `a ↑ α₁`, by the alternating-sum identity `SignClassification.gbinom_alt_sum`. -/
theorem tendsto_cornerPoly_eval_one {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) {D : ℕ}
    (hD : (D : ℝ) + 1 < α₁ + α₂) :
    Tendsto (fun a : ℝ => eulerBeta α₁ α₂ *
        ((α₁ - a) * (-(Polynomial.eval 1 (cornerPoly α₁ α₂ a D)))))
      (nhdsWithin α₁ (Iio α₁)) (𝓝 (-((-1 : ℝ) ^ D * gbinom (α₁ - 2) D))) := by
  have hrw : ∀ a : ℝ, eulerBeta α₁ α₂ *
      ((α₁ - a) * (-(Polynomial.eval 1 (cornerPoly α₁ α₂ a D))))
        = -∑ j ∈ Finset.range (D + 1),
            eulerBeta α₁ α₂ * ((α₁ - a) * cornerPolyCoeff α₁ α₂ a j) := by
    intro a
    rw [eval_cornerPoly_one, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
  simp only [hrw]
  have hlim : ∀ j ∈ Finset.range (D + 1),
      Tendsto (fun a : ℝ => eulerBeta α₁ α₂ * ((α₁ - a) * cornerPolyCoeff α₁ α₂ a j))
        (nhdsWithin α₁ (Iio α₁)) (𝓝 ((-1 : ℝ) ^ j * gbinom (α₁ - 1) j)) := by
    intro j hj
    exact tendsto_cornerPolyCoeff h₁ h₂ hD (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hsum := tendsto_finsetSum _ hlim
  rw [gbinom_alt_sum (α₁ - 1) D, show α₁ - 1 - 1 = α₁ - 2 from by ring] at hsum
  exact hsum.neg

/-! ## The one-atom datum and its residue at the distinguished point -/

/-- The **unsubtracted one-atom kernel** `K_a`: the superposition, against the homogeneous left
datum `σ^{a-1} 1_{s<0}\,ds`, of the Euler kernel of the pair `(-σ, 1)`.  It is supported in
`(-∞, 1)`, the atom sitting at `t = 1`. -/
noncomputable def oneAtomKernel (α₁ α₂ a x : ℝ) : ℝ :=
  if x < 1 then ∫ σ in Ioi (max 0 (-x)), σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 x else 0

/-- **The one-atom kernel vanishes at the distinguished point.**  The Euler kernel of the pair
`(-σ, 1)` carries the factor `(1 - x)^{α₁ - 1}`, which vanishes at `x = 1` because `α₁ > 1` in
every corner triangle; past the atom the kernel is identically zero. -/
lemma oneAtomKernel_one (α₁ α₂ a : ℝ) : oneAtomKernel α₁ α₂ a 1 = 0 := by
  rw [oneAtomKernel]
  simp

/-- The integrand of the one-atom kernel does vanish identically at `x = 1` as well, so the
definition above agrees with the limit from the left: the factor `(1-x)^{α₁-1}` of the Euler
kernel is `0^{α₁-1} = 0` for `α₁ > 1`. -/
lemma eulerKernel_at_one {α₁ : ℝ} (hα₁ : 1 < α₁) (α₂ σ : ℝ) :
    eulerKernel α₁ α₂ (-σ) 1 1 = 0 := by
  rw [eulerKernel, show (1 : ℝ) - 1 = 0 from by ring,
    Real.zero_rpow (by linarith : α₁ - 1 ≠ 0)]
  ring

/-- The **`D`-th order subtracted one-atom datum** `G_a = K_a - P_a`. -/
noncomputable def cornerDatum (α₁ α₂ a : ℝ) (D : ℕ) (x : ℝ) : ℝ :=
  oneAtomKernel α₁ α₂ a x - Polynomial.eval x (cornerPoly α₁ α₂ a D)

lemma cornerDatum_one (α₁ α₂ a : ℝ) (D : ℕ) :
    cornerDatum α₁ α₂ a D 1 = -(Polynomial.eval 1 (cornerPoly α₁ α₂ a D)) := by
  rw [cornerDatum, oneAtomKernel_one, zero_sub]

/-- **The corner residue of the subtracted datum at the distinguished point.**

`B(α₁,α₂) (α₁ - a) G_a(1) → -(-1)^D C(α₁ - 2, D)` as `a ↑ α₁`. -/
theorem tendsto_cornerDatum_one {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) {D : ℕ}
    (hD : (D : ℝ) + 1 < α₁ + α₂) :
    Tendsto (fun a : ℝ => eulerBeta α₁ α₂ * ((α₁ - a) * cornerDatum α₁ α₂ a D 1))
      (nhdsWithin α₁ (Iio α₁)) (𝓝 (-((-1 : ℝ) ^ D * gbinom (α₁ - 2) D))) := by
  have hrw : ∀ a : ℝ, eulerBeta α₁ α₂ * ((α₁ - a) * cornerDatum α₁ α₂ a D 1)
      = eulerBeta α₁ α₂ * ((α₁ - a) * (-(Polynomial.eval 1 (cornerPoly α₁ α₂ a D)))) := by
    intro a
    rw [cornerDatum_one]
  simp only [hrw]
  exact tendsto_cornerPoly_eval_one h₁ h₂ hD

/-! ## The corner triangles: sign of the datum at the distinguished point -/

lemma corner_order_pos {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : δ < 1) : 0 < 2 * (m : ℝ) - δ := by
  have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

lemma corner_degree_cast {m₁ m₂ : ℕ} (_hm₁ : 1 ≤ m₁) (_hm₂ : 1 ≤ m₂) :
    ((2 * m₁ + 2 * m₂ - 2 : ℕ) : ℝ) = 2 * (m₁ : ℝ) + 2 * (m₂ : ℝ) - 2 := by
  have h : 2 ≤ 2 * m₁ + 2 * m₂ := by omega
  rw [Nat.cast_sub h]
  push_cast
  ring

lemma corner_degree_even {m₁ m₂ : ℕ} (_hm₁ : 1 ≤ m₁) (_hm₂ : 1 ≤ m₂) :
    Even (2 * m₁ + 2 * m₂ - 2) := Nat.even_iff.2 (by omega)

/-- **The corner residue, with the sign.**  On a corner triangle `(2m₁ - δ₁, 2m₂ - δ₂)` with
`δ₁ > 0`, `δ₂ ≥ 0` and `δ₁ + δ₂ < 1`, and with `D = 2m₁ + 2m₂ - 2`,

`B(α₁,α₂) (α₁ - a) G_a(1) → -C(α₁ - 2, D) = -cornerCoefficient α₁ m₁ m₂`,

the right-hand side being strictly negative by `cornerCoefficient_pos`. -/
theorem tendsto_cornerDatum_one_corner {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ < 1) :
    Tendsto (fun a : ℝ => eulerBeta (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂) *
        ((2 * (m₁ : ℝ) - δ₁ - a) *
          cornerDatum (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂) a (2 * m₁ + 2 * m₂ - 2) 1))
      (nhdsWithin (2 * (m₁ : ℝ) - δ₁) (Iio (2 * (m₁ : ℝ) - δ₁)))
      (𝓝 (-cornerCoefficient (2 * (m₁ : ℝ) - δ₁) m₁ m₂)) := by
  have hδ₁' : δ₁ < 1 := by linarith
  have hδ₂' : δ₂ < 1 := by linarith
  have h₁ : (0 : ℝ) < 2 * (m₁ : ℝ) - δ₁ := corner_order_pos hm₁ hδ₁'
  have h₂ : (0 : ℝ) < 2 * (m₂ : ℝ) - δ₂ := corner_order_pos hm₂ hδ₂'
  have hD : ((2 * m₁ + 2 * m₂ - 2 : ℕ) : ℝ) + 1
      < (2 * (m₁ : ℝ) - δ₁) + (2 * (m₂ : ℝ) - δ₂) := by
    rw [corner_degree_cast hm₁ hm₂]
    linarith
  have h := tendsto_cornerDatum_one h₁ h₂ hD
  rwa [(corner_degree_even hm₁ hm₂).neg_one_pow, one_mul, ← cornerCoefficient] at h

/-- **The subtracted one-atom datum is negative at the distinguished point** for every exponent
`a` close enough to `α₁` from below, on every corner triangle with positive first defect.  This
is the sign input of the corner-triangle elimination: it combines the residue above with the
strict positivity of the corner coefficient off the even lattice
(`CornerTriangleElimination.cornerCoefficient_pos`) through `eventually_neg_of_residue`. -/
theorem eventually_cornerDatum_one_neg {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ < 1) :
    ∀ᶠ a in nhdsWithin (2 * (m₁ : ℝ) - δ₁) (Iio (2 * (m₁ : ℝ) - δ₁)),
      cornerDatum (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂) a (2 * m₁ + 2 * m₂ - 2) 1 < 0 := by
  have hδ₁' : δ₁ < 1 := by linarith
  have hδ₂' : δ₂ < 1 := by linarith
  have h₁ : (0 : ℝ) < 2 * (m₁ : ℝ) - δ₁ := corner_order_pos hm₁ hδ₁'
  have h₂ : (0 : ℝ) < 2 * (m₂ : ℝ) - δ₂ := corner_order_pos hm₂ hδ₂'
  have hB : 0 < eulerBeta (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂) := eulerBeta_pos h₁ h₂
  have hc : 0 < cornerCoefficient (2 * (m₁ : ℝ) - δ₁) m₁ m₂ :=
    cornerCoefficient_pos hm₁ hm₂ hδ₁ hδ₁'
  have hlim := tendsto_cornerDatum_one_corner hm₁ hm₂ hδ₁ hδ₂ hδ
  have hlim' : Tendsto (fun a : ℝ => (2 * (m₁ : ℝ) - δ₁ - a) *
      (eulerBeta (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂) *
        cornerDatum (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂) a (2 * m₁ + 2 * m₂ - 2) 1))
      (nhdsWithin (2 * (m₁ : ℝ) - δ₁) (Iio (2 * (m₁ : ℝ) - δ₁)))
      (𝓝 (-cornerCoefficient (2 * (m₁ : ℝ) - δ₁) m₁ m₂)) := by
    refine hlim.congr fun a => ?_
    ring
  have hev := eventually_neg_of_residue hc hlim'
  filter_upwards [hev] with a ha
  nlinarith [hB]

/-! ## Convergence of the bi-infinite lacunary superposition at both ends -/

section Lacunary

lemma rpow_neg_mul_le_one_iff {l₀ : ℝ} (hl₀ : 0 < l₀) (e T : ℝ) :
    l₀ ^ (-e) * T ≤ 1 ↔ T ≤ l₀ ^ e := by
  have hp : 0 < l₀ ^ e := Real.rpow_pos_of_pos hl₀ e
  rw [Real.rpow_neg hl₀.le, inv_mul_eq_div, div_le_one hp]

lemma one_le_rpow_neg_mul_iff {l₀ : ℝ} (hl₀ : 0 < l₀) (e T : ℝ) :
    1 ≤ l₀ ^ (-e) * T ↔ l₀ ^ e ≤ T := by
  have hp : 0 < l₀ ^ e := Real.rpow_pos_of_pos hl₀ e
  rw [Real.rpow_neg hl₀.le, inv_mul_eq_div, le_div_iff₀ hp, one_mul]

/-- The bound on a single term of the lacunary superposition in the small-argument regime. -/
lemma abs_lacunary_term_small {l₀ κ θ C : ℝ} (hl₀ : 1 < l₀) {G : ℝ → ℝ}
    (hsmall : ∀ x : ℝ, |x| ≤ 1 → |G x| ≤ C * |x| ^ θ) {τ k : ℝ}
    (hk : l₀ ^ (-k) * |τ| ≤ 1) :
    |l₀ ^ (k * (κ - 1)) * G (l₀ ^ (-k) * τ)| ≤ C * |τ| ^ θ * l₀ ^ (k * (κ - 1 - θ)) := by
  have hl₀0 : (0 : ℝ) < l₀ := by linarith
  have hp : (0 : ℝ) < l₀ ^ (-k) := Real.rpow_pos_of_pos hl₀0 _
  have habs : |l₀ ^ (-k) * τ| = l₀ ^ (-k) * |τ| := by rw [abs_mul, abs_of_pos hp]
  have hG := hsmall (l₀ ^ (-k) * τ) (by rw [habs]; exact hk)
  rw [habs] at hG
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl₀0 (k * (κ - 1)))]
  have hstep : l₀ ^ (k * (κ - 1)) * |G (l₀ ^ (-k) * τ)|
      ≤ l₀ ^ (k * (κ - 1)) * (C * (l₀ ^ (-k) * |τ|) ^ θ) :=
    mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hl₀0.le _)
  refine hstep.trans_eq ?_
  have e1 : (l₀ ^ (-k)) ^ θ = l₀ ^ ((-k) * θ) := (Real.rpow_mul hl₀0.le _ _).symm
  have e2 : l₀ ^ (k * (κ - 1)) * l₀ ^ ((-k) * θ) = l₀ ^ (k * (κ - 1 - θ)) := by
    rw [← Real.rpow_add hl₀0]
    congr 1
    ring
  rw [Real.mul_rpow hp.le (abs_nonneg τ), e1]
  calc l₀ ^ (k * (κ - 1)) * (C * (l₀ ^ ((-k) * θ) * |τ| ^ θ))
      = C * |τ| ^ θ * (l₀ ^ (k * (κ - 1)) * l₀ ^ ((-k) * θ)) := by ring
    _ = C * |τ| ^ θ * l₀ ^ (k * (κ - 1 - θ)) := by rw [e2]

/-- The bound on a single term of the lacunary superposition in the large-argument regime. -/
lemma abs_lacunary_term_large {l₀ κ dg C : ℝ} (hl₀ : 1 < l₀) {G : ℝ → ℝ}
    (hlarge : ∀ x : ℝ, 1 ≤ |x| → |G x| ≤ C * |x| ^ dg) {τ k : ℝ}
    (hk : 1 ≤ l₀ ^ (-k) * |τ|) :
    |l₀ ^ (k * (κ - 1)) * G (l₀ ^ (-k) * τ)| ≤ C * |τ| ^ dg * l₀ ^ (k * (κ - 1 - dg)) := by
  have hl₀0 : (0 : ℝ) < l₀ := by linarith
  have hp : (0 : ℝ) < l₀ ^ (-k) := Real.rpow_pos_of_pos hl₀0 _
  have habs : |l₀ ^ (-k) * τ| = l₀ ^ (-k) * |τ| := by rw [abs_mul, abs_of_pos hp]
  have hG := hlarge (l₀ ^ (-k) * τ) (by rw [habs]; exact hk)
  rw [habs] at hG
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl₀0 (k * (κ - 1)))]
  have hstep : l₀ ^ (k * (κ - 1)) * |G (l₀ ^ (-k) * τ)|
      ≤ l₀ ^ (k * (κ - 1)) * (C * (l₀ ^ (-k) * |τ|) ^ dg) :=
    mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hl₀0.le _)
  refine hstep.trans_eq ?_
  have e1 : (l₀ ^ (-k)) ^ dg = l₀ ^ ((-k) * dg) := (Real.rpow_mul hl₀0.le _ _).symm
  have e2 : l₀ ^ (k * (κ - 1)) * l₀ ^ ((-k) * dg) = l₀ ^ (k * (κ - 1 - dg)) := by
    rw [← Real.rpow_add hl₀0]
    congr 1
    ring
  rw [Real.mul_rpow hp.le (abs_nonneg τ), e1]
  calc l₀ ^ (k * (κ - 1)) * (C * (l₀ ^ ((-k) * dg) * |τ| ^ dg))
      = C * |τ| ^ dg * (l₀ ^ (k * (κ - 1)) * l₀ ^ ((-k) * dg)) := by ring
    _ = C * |τ| ^ dg * l₀ ^ (k * (κ - 1 - dg)) := by rw [e2]

/-- **The bi-infinite lacunary superposition converges absolutely at both ends.**

If a datum `G` obeys the two tail bounds `|G x| ≤ C |x|^θ` for `|x| ≤ 1` and `|G x| ≤ C |x|^{d}`
for `|x| ≥ 1`, and if the homogeneity exponent `κ - 1` lies strictly between them,
`d < κ - 1 < θ`, then for every `τ ≠ 0` the family

`k ↦ λ₀^{k(κ-1)} G(λ₀^{-k} τ)`,  `k ∈ ℤ`,

is summable: at `k → +∞` with geometric ratio `λ₀^{κ-1-θ} < 1`, at `k → -∞` with geometric ratio
`λ₀^{d-(κ-1)} < 1`.  In the corner-triangle construction the two exponents are
`θ = a + α₂ - 1` and `d = D`, and the two margins are `θ - (κ-1) = α₂ - b > 0` and
`(κ-1) - d = a + b - 1 - D > 0`. -/
theorem summable_lacunary {l₀ κ θ dg C : ℝ} (hl₀ : 1 < l₀) {G : ℝ → ℝ}
    (hsmall : ∀ x : ℝ, |x| ≤ 1 → |G x| ≤ C * |x| ^ θ)
    (hlarge : ∀ x : ℝ, 1 ≤ |x| → |G x| ≤ C * |x| ^ dg)
    (hdg : dg < κ - 1) (hθ : κ - 1 < θ) {τ : ℝ} (hτ : τ ≠ 0) :
    Summable fun k : ℤ => l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * τ) := by
  have hl₀0 : (0 : ℝ) < l₀ := by linarith
  have hT : 0 < |τ| := abs_pos.2 hτ
  have hr₁ : l₀ ^ (κ - 1 - θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
  have hr₁0 : (0 : ℝ) ≤ l₀ ^ (κ - 1 - θ) := (Real.rpow_pos_of_pos hl₀0 _).le
  have hr₂ : l₀ ^ (dg - (κ - 1)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
  have hr₂0 : (0 : ℝ) ≤ l₀ ^ (dg - (κ - 1)) := (Real.rpow_pos_of_pos hl₀0 _).le
  obtain ⟨K, hK⟩ : ∃ n : ℕ, |τ| < l₀ ^ n :=
    ((tendsto_pow_atTop_atTop_of_one_lt hl₀).eventually_gt_atTop |τ|).exists
  obtain ⟨L, hL⟩ : ∃ n : ℕ, |τ|⁻¹ < l₀ ^ n :=
    ((tendsto_pow_atTop_atTop_of_one_lt hl₀).eventually_gt_atTop |τ|⁻¹).exists
  refine Summable.of_nat_of_neg ?_ ?_
  · rw [← summable_nat_add_iff K]
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr₁0 hr₁).mul_left
        (C * |τ| ^ θ * l₀ ^ ((K : ℝ) * (κ - 1 - θ)))) ?_
    intro n
    have hcast : (((n + K : ℕ) : ℤ) : ℝ) = (n : ℝ) + (K : ℝ) := by push_cast; ring
    have hmono : l₀ ^ ((K : ℝ)) ≤ l₀ ^ ((n : ℝ) + (K : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hl₀.le ?_
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hKR : (l₀ : ℝ) ^ (K : ℕ) = l₀ ^ ((K : ℝ)) := (Real.rpow_natCast l₀ K).symm
    have hle : l₀ ^ (-((n : ℝ) + (K : ℝ))) * |τ| ≤ 1 := by
      rw [rpow_neg_mul_le_one_iff hl₀0]
      rw [hKR] at hK
      linarith
    have hb := abs_lacunary_term_small (κ := κ) hl₀ hsmall hle
    rw [Real.norm_eq_abs]
    simp only [hcast]
    refine hb.trans_eq ?_
    have e : l₀ ^ (((n : ℝ) + (K : ℝ)) * (κ - 1 - θ))
        = l₀ ^ ((K : ℝ) * (κ - 1 - θ)) * (l₀ ^ (κ - 1 - θ)) ^ n := by
      rw [← Real.rpow_natCast (l₀ ^ (κ - 1 - θ)) n, ← Real.rpow_mul hl₀0.le,
        ← Real.rpow_add hl₀0]
      congr 1
      ring
    rw [e]
    ring
  · rw [← summable_nat_add_iff L]
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr₂0 hr₂).mul_left
        (C * |τ| ^ dg * l₀ ^ (-(L : ℝ) * (κ - 1 - dg)))) ?_
    intro n
    have hcast : ((-((n + L : ℕ) : ℤ) : ℤ) : ℝ) = -((n : ℝ) + (L : ℝ)) := by push_cast; ring
    have hmono : l₀ ^ ((L : ℝ)) ≤ l₀ ^ ((n : ℝ) + (L : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hl₀.le ?_
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hLR : (l₀ : ℝ) ^ (L : ℕ) = l₀ ^ ((L : ℝ)) := (Real.rpow_natCast l₀ L).symm
    have hge : 1 ≤ l₀ ^ (-(-((n : ℝ) + (L : ℝ)))) * |τ| := by
      rw [one_le_rpow_neg_mul_iff hl₀0]
      rw [hLR] at hL
      have hLpos : (0 : ℝ) < l₀ ^ ((L : ℝ)) := Real.rpow_pos_of_pos hl₀0 _
      have h1 : (1 : ℝ) < l₀ ^ ((L : ℝ)) * |τ| := by
        have h := mul_lt_mul_of_pos_right hL hT
        rwa [inv_mul_cancel₀ hT.ne'] at h
      have h2 : l₀ ^ (-((n : ℝ) + (L : ℝ))) = (l₀ ^ ((n : ℝ) + (L : ℝ)))⁻¹ :=
        Real.rpow_neg hl₀0.le _
      have hstep1 : l₀ ^ (-((n : ℝ) + (L : ℝ))) ≤ (l₀ ^ ((L : ℝ)))⁻¹ := by
        rw [h2]
        exact inv_anti₀ hLpos hmono
      have hstep2 : (l₀ ^ ((L : ℝ)))⁻¹ < |τ| := by
        rw [inv_eq_one_div, div_lt_iff₀ hLpos]
        linarith [h1, mul_comm (l₀ ^ ((L : ℝ))) |τ|]
      linarith
    have hb := abs_lacunary_term_large (κ := κ) hl₀ hlarge hge
    rw [Real.norm_eq_abs]
    simp only [hcast]
    refine hb.trans_eq ?_
    have e : l₀ ^ (-((n : ℝ) + (L : ℝ)) * (κ - 1 - dg))
        = l₀ ^ (-(L : ℝ) * (κ - 1 - dg)) * (l₀ ^ (dg - (κ - 1))) ^ n := by
      rw [← Real.rpow_natCast (l₀ ^ (dg - (κ - 1))) n, ← Real.rpow_mul hl₀0.le,
        ← Real.rpow_add hl₀0]
      congr 1
      ring
    rw [e]
    ring

/-- The **bi-infinite lacunary superposition** of a datum `G` with ratio `λ₀` and homogeneity
exponent `κ - 1`. -/
noncomputable def lacunarySum (l₀ κ : ℝ) (G : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∑' k : ℤ, l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * τ)

/-- **The lacunary superposition is `λ₀`-homogeneous of degree `κ - 1`.**  This is the shift
`k ↦ k + 1` of the index, and it needs no convergence hypothesis: both sides vanish when the
family fails to be summable. -/
theorem lacunarySum_homogeneous {l₀ κ : ℝ} (hl₀ : 1 < l₀) (G : ℝ → ℝ) (τ : ℝ) :
    lacunarySum l₀ κ G (l₀ * τ) = l₀ ^ (κ - 1) * lacunarySum l₀ κ G τ := by
  have hl₀0 : (0 : ℝ) < l₀ := by linarith
  have hterm : ∀ k : ℤ, l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * (l₀ * τ))
      = l₀ ^ (κ - 1) * (l₀ ^ ((((k - 1 : ℤ)) : ℝ) * (κ - 1)) *
          G (l₀ ^ (-(((k - 1 : ℤ)) : ℝ)) * τ)) := by
    intro k
    have hcast : (((k - 1 : ℤ)) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
    rw [hcast]
    have e1 : l₀ ^ (-((k : ℝ) - 1)) * τ = l₀ ^ (-(k : ℝ)) * (l₀ * τ) := by
      rw [show -((k : ℝ) - 1) = -(k : ℝ) + 1 from by ring, Real.rpow_add hl₀0,
        Real.rpow_one]
      ring
    have e2 : l₀ ^ (κ - 1) * l₀ ^ (((k : ℝ) - 1) * (κ - 1)) = l₀ ^ ((k : ℝ) * (κ - 1)) := by
      rw [← Real.rpow_add hl₀0]
      congr 1
      ring
    rw [e1, ← e2]
    ring
  have hshift : ∑' k : ℤ, l₀ ^ ((((k - 1 : ℤ)) : ℝ) * (κ - 1)) *
      G (l₀ ^ (-(((k - 1 : ℤ)) : ℝ)) * τ)
      = ∑' j : ℤ, l₀ ^ ((j : ℝ) * (κ - 1)) * G (l₀ ^ (-(j : ℝ)) * τ) := by
    have hfun : (fun k : ℤ => l₀ ^ ((((k - 1 : ℤ)) : ℝ) * (κ - 1)) *
        G (l₀ ^ (-(((k - 1 : ℤ)) : ℝ)) * τ))
        = fun k : ℤ => (fun j : ℤ => l₀ ^ ((j : ℝ) * (κ - 1)) * G (l₀ ^ (-(j : ℝ)) * τ))
            ((Equiv.subRight (1 : ℤ)) k) := by
      funext k
      simp only [Equiv.subRight_apply]
    rw [hfun]
    exact (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun j : ℤ => l₀ ^ ((j : ℝ) * (κ - 1)) * G (l₀ ^ (-(j : ℝ)) * τ))
  rw [lacunarySum, lacunarySum, tsum_congr hterm, tsum_mul_left, hshift]

/-- **A datum bounded by a homogeneous profile is admissible for the weight.**  If
`|f(τ)| ≤ M |τ|^{κ-1}` for all `τ` and `0 < κ < N`, then `|f| (1+|τ|)^{-N}` is integrable on the
line.  This is the fourth requirement of `CornerTriangleElimination.CornerWitness`, and the
`λ₀`-homogeneous superposition of degree `κ - 1` satisfies such a bound as soon as it is bounded
on one annulus `[1, λ₀]`. -/
theorem integrable_abs_mul_weight_of_homogeneous_bound {κ N M : ℝ} (hκ : 0 < κ) (hκN : κ < N)
    {f : ℝ → ℝ} (hmeas : Measurable f) (hbound : ∀ τ : ℝ, |f τ| ≤ M * |τ| ^ (κ - 1)) :
    Integrable (fun τ : ℝ => |f τ| * weight N τ) := by
  have hM : 0 ≤ M := by
    have h := hbound 1
    have h1 : |(1 : ℝ)| ^ (κ - 1) = 1 := by
      rw [abs_one, Real.one_rpow]
    rw [h1, mul_one] at h
    exact le_trans (abs_nonneg _) h
  refine ((integrable_abs_rpow_mul_weight hκ hκN).const_mul M).mono' ?_
    (Eventually.of_forall fun τ => ?_)
  · exact ((hmeas.abs).mul (continuous_weight N).measurable).aestronglyMeasurable
  · have hw : (0 : ℝ) ≤ weight N τ := weight_nonneg N τ
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hw]
    calc |f τ| * weight N τ ≤ (M * |τ| ^ (κ - 1)) * weight N τ :=
          mul_le_mul_of_nonneg_right (hbound τ) hw
      _ = M * (|τ| ^ (κ - 1) * weight N τ) := by ring

end Lacunary

/-! ## The binomial remainder at a real exponent -/

section BinomialRemainder

/-- The falling-factorial identity `k C(β, k) = β C(β-1, k-1)`: the derivative rule for the
generalised binomial coefficients. -/
lemma gbinom_mul_succ (β : ℝ) (m : ℕ) :
    gbinom β (m + 1) * ((m : ℝ) + 1) = β * gbinom (β - 1) m := by
  unfold gbinom
  rw [prod_range_succ_sub β m]
  have hfac : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  have hk : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  field_simp

/-- The **`n`-th order binomial remainder at a real exponent**,
`R_n^β(u) = (1+u)^β - ∑_{k ≤ n} C(β, k) u^k`. -/
noncomputable def binomRemainder (β : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (1 + u) ^ β - ∑ k ∈ Finset.range (n + 1), gbinom β k * u ^ k

lemma binomRemainder_zero (β : ℝ) (n : ℕ) : binomRemainder β n 0 = 0 := by
  unfold binomRemainder
  rw [show (1 : ℝ) + 0 = 1 from by ring, Real.one_rpow,
    Finset.sum_eq_single (0 : ℕ) (fun b _ hb => by rw [zero_pow hb, mul_zero])
      (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos n)) h)]
  simp

lemma hasDerivAt_one_add_rpow (β : ℝ) {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (fun t : ℝ => (1 + t) ^ β) (β * (1 + u) ^ (β - 1)) u := by
  have hb : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
    simpa using (hasDerivAt_id u).const_add (1 : ℝ)
  have h := hb.rpow_const (p := β) (Or.inl hu.ne')
  simpa using h

lemma hasDerivAt_binomRemainder_zero (β : ℝ) {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (binomRemainder β 0) (β * (1 + u) ^ (β - 1)) u := by
  have h2 : binomRemainder β 0 = fun t : ℝ => (1 + t) ^ β - 1 := by
    funext t
    simp [binomRemainder]
  rw [h2]
  simpa using (hasDerivAt_one_add_rpow β hu).sub_const 1

/-- **Differentiating the binomial remainder lowers both indices.**
`d/du R_{n+1}^β(u) = β R_n^{β-1}(u)`. -/
lemma hasDerivAt_binomRemainder (β : ℝ) (n : ℕ) {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (binomRemainder β (n + 1)) (β * binomRemainder (β - 1) n u) u := by
  have h1 := hasDerivAt_one_add_rpow β hu
  have hpoly : ∀ k : ℕ, HasDerivAt (fun t : ℝ => gbinom β k * t ^ k)
      (gbinom β k * ((k : ℝ) * u ^ (k - 1))) u := by
    intro k
    simpa using ((hasDerivAt_pow k u).const_mul (gbinom β k))
  have h2 : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (n + 2), gbinom β k * t ^ k)
      (∑ k ∈ Finset.range (n + 2), gbinom β k * ((k : ℝ) * u ^ (k - 1))) u := by
    have hs := HasDerivAt.sum (fun k (_ : k ∈ Finset.range (n + 2)) => hpoly k)
    have heq : (∑ k ∈ Finset.range (n + 2), fun t : ℝ => gbinom β k * t ^ k)
        = fun t : ℝ => ∑ k ∈ Finset.range (n + 2), gbinom β k * t ^ k := by
      funext t
      rw [Finset.sum_apply]
    rwa [heq] at hs
  have hsum : ∑ k ∈ Finset.range (n + 2), gbinom β k * ((k : ℝ) * u ^ (k - 1))
      = β * ∑ k ∈ Finset.range (n + 1), gbinom (β - 1) k * u ^ k := by
    rw [Finset.sum_range_succ' (fun k : ℕ => gbinom β k * ((k : ℝ) * u ^ (k - 1))) (n + 1)]
    have hzero : gbinom β 0 * (((0 : ℕ) : ℝ) * u ^ ((0 : ℕ) - 1)) = 0 := by simp
    rw [hzero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [Nat.add_sub_cancel, hcast, ← mul_assoc, gbinom_mul_succ β k, mul_assoc]
  have h3 := h1.sub h2
  rw [hsum] at h3
  have h4 : binomRemainder β (n + 1)
      = fun t : ℝ => (1 + t) ^ β - ∑ k ∈ Finset.range (n + 2), gbinom β k * t ^ k := by
    funext t
    rw [binomRemainder]
  rw [h4]
  convert h3 using 1
  rw [binomRemainder]
  ring

lemma abs_le_abs_of_mem_uIcc_zero {t u : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) u) : |t| ≤ |u| := by
  rcases le_total (0 : ℝ) u with h | h
  · rw [Set.uIcc_of_le h] at ht
    rw [abs_of_nonneg ht.1, abs_of_nonneg h]
    exact ht.2
  · rw [Set.uIcc_of_ge h] at ht
    rw [abs_of_nonpos ht.2, abs_of_nonpos h]
    linarith [ht.1]

lemma continuousOn_binomRemainder (β : ℝ) (n : ℕ) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ContinuousOn (binomRemainder β n) (Set.uIcc 0 u) := by
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht => Or.inl ?_
    have h1 : |t| ≤ |u| := abs_le_abs_of_mem_uIcc_zero ht
    have h2 : -(1 / 2 : ℝ) ≤ t := by
      have := neg_abs_le t
      linarith
    intro hcon
    rw [show (1 : ℝ) + t = 0 ↔ t = -1 from by constructor <;> intro h <;> linarith] at hcon
    rw [hcon] at h2
    linarith
  · exact (continuous_finsetSum (Finset.range (n + 1)) fun k _ =>
      continuous_const.mul (continuous_pow k)).continuousOn

/-- **The binomial remainder as an integral of the next one.** -/
lemma binomRemainder_eq_integral (β : ℝ) (n : ℕ) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    binomRemainder β (n + 1) u = β * ∫ t in (0 : ℝ)..u, binomRemainder (β - 1) n t := by
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) u, 0 < 1 + t := by
    intro t ht
    have h1 : |t| ≤ |u| := abs_le_abs_of_mem_uIcc_zero ht
    have h2 := neg_abs_le t
    linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (binomRemainder β (n + 1)) (β * binomRemainder (β - 1) n t) t :=
    fun t ht => hasDerivAt_binomRemainder β n (hpos t ht)
  have hint : IntervalIntegrable (fun t : ℝ => β * binomRemainder (β - 1) n t) volume 0 u :=
    (ContinuousOn.intervalIntegrable
      (continuousOn_const.mul (continuousOn_binomRemainder (β - 1) n hu)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [binomRemainder_zero, sub_zero] at hFTC
  rw [← hFTC, intervalIntegral.integral_const_mul]

/-- **The binomial remainder at a real exponent is of the expected order.**

For every real `β` and every `n` there is a constant `C` with

`|(1+u)^β - ∑_{k ≤ n} C(β,k) u^k| ≤ C |u|^{n+1}`   for `|u| ≤ 1/2`.

The proof is an induction on `n` along the identity `R_{n+1}^β = β ∫_0^u R_n^{β-1}`, which is the
fundamental theorem of calculus applied to the derivative rule `k C(β,k) = β C(β-1,k-1)`; the base
case is the same identity with the integrand `β(1+t)^{β-1}`, bounded on `[-1/2, 1/2]` by
`|β| ((1/2)^{β-1} + (3/2)^{β-1})`. -/
theorem exists_abs_binomRemainder_le : ∀ (n : ℕ) (β : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : ℝ, |u| ≤ 1 / 2 → |binomRemainder β n u| ≤ C * |u| ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
      intro β
      refine ⟨|β| * ((1 / 2 : ℝ) ^ (β - 1) + (3 / 2 : ℝ) ^ (β - 1)), by positivity, ?_⟩
      intro u hu
      have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) u, 0 < 1 + t := by
        intro t ht
        have h1 : |t| ≤ |u| := abs_le_abs_of_mem_uIcc_zero ht
        have h2 := neg_abs_le t
        linarith
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
          HasDerivAt (binomRemainder β 0) (β * (1 + t) ^ (β - 1)) t :=
        fun t ht => hasDerivAt_binomRemainder_zero β (hpos t ht)
      have hcont : ContinuousOn (fun t : ℝ => β * (1 + t) ^ (β - 1)) (Set.uIcc 0 u) := by
        refine continuousOn_const.mul ?_
        refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
          fun t ht => Or.inl (hpos t ht).ne'
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        hcont.intervalIntegrable
      rw [binomRemainder_zero, sub_zero] at hFTC
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) u,
          ‖β * (1 + t) ^ (β - 1)‖
            ≤ |β| * ((1 / 2 : ℝ) ^ (β - 1) + (3 / 2 : ℝ) ^ (β - 1)) := by
        intro t ht
        have htIcc : t ∈ Set.uIcc (0 : ℝ) u := Set.uIoc_subset_uIcc ht
        have h1 : |t| ≤ |u| := abs_le_abs_of_mem_uIcc_zero htIcc
        have h2 := neg_abs_le t
        have h3 := le_abs_self t
        have hlo : (1 / 2 : ℝ) ≤ 1 + t := by linarith
        have hhi : (1 : ℝ) + t ≤ 3 / 2 := by linarith
        have hmono : (1 + t) ^ (β - 1)
            ≤ (1 / 2 : ℝ) ^ (β - 1) + (3 / 2 : ℝ) ^ (β - 1) := by
          rcases le_total (0 : ℝ) (β - 1) with hβ | hβ
          · have := Real.rpow_le_rpow (by linarith) hhi hβ
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (β - 1) :=
              Real.rpow_nonneg (by norm_num) _
            linarith
          · have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hlo hβ
            have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (β - 1) :=
              Real.rpow_nonneg (by norm_num) _
            linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact mul_le_mul_of_nonneg_left hmono (abs_nonneg β)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [hFTC, Real.norm_eq_abs, sub_zero] at hnorm
      simpa using hnorm
  | succ n ih =>
      intro β
      obtain ⟨C, hC0, hC⟩ := ih (β - 1)
      refine ⟨|β| * C, by positivity, ?_⟩
      intro u hu
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) u,
          ‖binomRemainder (β - 1) n t‖ ≤ C * |u| ^ (n + 1) := by
        intro t ht
        have htIcc : t ∈ Set.uIcc (0 : ℝ) u := Set.uIoc_subset_uIcc ht
        have h1 : |t| ≤ |u| := abs_le_abs_of_mem_uIcc_zero htIcc
        have h2 := hC t (le_trans h1 hu)
        have h3 : |t| ^ (n + 1) ≤ |u| ^ (n + 1) :=
          pow_le_pow_left₀ (abs_nonneg t) h1 (n + 1)
        rw [Real.norm_eq_abs]
        exact le_trans h2 (mul_le_mul_of_nonneg_left h3 hC0)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero] at hnorm
      rw [binomRemainder_eq_integral β n hu, abs_mul]
      calc |β| * |∫ t in (0 : ℝ)..u, binomRemainder (β - 1) n t|
          ≤ |β| * (C * |u| ^ (n + 1) * |u|) :=
            mul_le_mul_of_nonneg_left hnorm (abs_nonneg β)
        _ = |β| * C * |u| ^ (n + 1 + 1) := by rw [pow_succ]; ring

end BinomialRemainder

/-! ## Regularity and two-sided tail bounds of the subtracted one-atom datum -/

section TailBoundsAndRegularity

private lemma integrableOn_rpow_mul_one_add_rpow {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun σ : ℝ => σ ^ (u - 1) * (1 + σ) ^ (-(u + v))) (Ioi 0) := by
  by_contra hni
  have h0 : ∫ σ in Ioi (0 : ℝ), σ ^ (u - 1) * (1 + σ) ^ (-(u + v)) = 0 :=
    MeasureTheory.integral_undef hni
  rw [integral_Ioi_rpow_mul_add_rpow u v one_pos, Real.one_rpow, mul_one] at h0
  exact (eulerBeta_pos hu hv).ne' h0

private lemma setIntegral_mono_subset {f g : ℝ → ℝ} {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf_meas : AEStronglyMeasurable f (volume.restrict s))
    (hg_int : IntegrableOn g t)
    (hfg : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ g x) (hg0 : ∀ x ∈ t, 0 ≤ g x) :
    ∫ x in s, f x ≤ ∫ x in t, g x := by
  have hgs : IntegrableOn g s := hg_int.mono_set hst
  have hfs : IntegrableOn f s := hgs.mono' hf_meas
    ((ae_restrict_mem hs).mono fun x hx => by
      rw [Real.norm_of_nonneg (hfg x hx).1]
      exact (hfg x hx).2)
  calc ∫ x in s, f x ≤ ∫ x in s, g x :=
        setIntegral_mono_on hfs hgs hs (fun x hx => (hfg x hx).2)
    _ ≤ ∫ x in t, g x :=
        setIntegral_mono_set hg_int ((ae_restrict_mem ht).mono fun x hx => hg0 x hx)
          (Eventually.of_forall hst)

/-- Globally continuous extension of the one-atom integrand on `(0, ∞)` when `α₁, α₂ > 1`. -/
private noncomputable def oneAtomIntegrand (α₁ α₂ a x σ : ℝ) : ℝ :=
  (eulerBeta α₁ α₂)⁻¹ * σ ^ (a - 1) * (1 + σ) ^ (1 - (α₁ + α₂)) *
    ((max 0 (x + σ)) ^ (α₂ - 1) * (max 0 (1 - x)) ^ (α₁ - 1))

private lemma continuous_oneAtomIntegrand_x {α₁ α₂ : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (a σ : ℝ) : Continuous (fun x : ℝ => oneAtomIntegrand α₁ α₂ a x σ) := by
  unfold oneAtomIntegrand
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · exact (continuous_const.max (continuous_id.add continuous_const)).rpow_const
      fun _ => Or.inr (by linarith)
  · exact (continuous_const.max (continuous_const.sub continuous_id)).rpow_const
      fun _ => Or.inr (by linarith)

private lemma measurable_oneAtomIntegrand_sigma (α₁ α₂ a x : ℝ) :
    Measurable (fun σ : ℝ => oneAtomIntegrand α₁ α₂ a x σ) := by
  unfold oneAtomIntegrand
  fun_prop

private lemma oneAtomIntegrand_eq_zero_of_ge_one {α₁ : ℝ} (h₁ : 1 < α₁)
    (α₂ a : ℝ) {x : ℝ} (hx : 1 ≤ x) (σ : ℝ) :
    oneAtomIntegrand α₁ α₂ a x σ = 0 := by
  unfold oneAtomIntegrand
  rw [max_eq_left (by linarith : 1 - x ≤ 0), Real.zero_rpow (by linarith : α₁ - 1 ≠ 0)]
  ring

private lemma oneAtomIntegrand_eq_zero_of_le_neg {α₂ : ℝ} (h₂ : 1 < α₂)
    (α₁ a x : ℝ) {σ : ℝ} (hσ : σ ≤ -x) :
    oneAtomIntegrand α₁ α₂ a x σ = 0 := by
  unfold oneAtomIntegrand
  rw [max_eq_left (by linarith : x + σ ≤ 0), Real.zero_rpow (by linarith : α₂ - 1 ≠ 0)]
  ring

private lemma oneAtomIntegrand_eq_eulerKernel {α₁ α₂ a x σ : ℝ}
    (hx : x < 1) (hσ : -x < σ) :
    oneAtomIntegrand α₁ α₂ a x σ = σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 x := by
  unfold oneAtomIntegrand eulerKernel
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ x + σ),
    max_eq_right (by linarith : (0 : ℝ) ≤ 1 - x),
    show x - -σ = x + σ from by ring, show (1 : ℝ) - -σ = 1 + σ from by ring]
  ring

private lemma oneAtomIntegrand_nonneg {α₁ α₂ : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (a x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ oneAtomIntegrand α₁ α₂ a x σ := by
  have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos (by linarith) (by linarith)
  have hm1 : 0 ≤ max 0 (x + σ) := le_max_left _ _
  have hm2 : 0 ≤ max 0 (1 - x) := le_max_left _ _
  unfold oneAtomIntegrand
  positivity

private lemma oneAtomIntegrand_le_majorant {α₁ α₂ : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (a : ℝ) {R x : ℝ} (hx : |x| ≤ R) (hR : 0 ≤ R) {σ : ℝ} (hσ : 0 < σ) :
    oneAtomIntegrand α₁ α₂ a x σ
      ≤ (eulerBeta α₁ α₂)⁻¹ * (1 + R) ^ (α₁ - 1) *
          (σ ^ (a - 1) * (1 + σ) ^ (-(a + (α₁ - a)))) := by
  by_cases hlt1 : x < 1
  · by_cases hlt2 : -x < σ
    · have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos (by linarith) (by linarith)
      have hxR : -R ≤ x := (abs_le.1 hx).1
      have h1x : 0 < 1 - x := by linarith
      have h1x_le : 1 - x ≤ 1 + R := by linarith
      have hxσ : 0 < x + σ := by linarith
      have hxσ_le : x + σ ≤ 1 + σ := by linarith
      have hp1 : (max 0 (x + σ)) ^ (α₂ - 1) ≤ (1 + σ) ^ (α₂ - 1) := by
        rw [max_eq_right hxσ.le]
        exact Real.rpow_le_rpow hxσ.le hxσ_le (by linarith)
      have hp2 : (max 0 (1 - x)) ^ (α₁ - 1) ≤ (1 + R) ^ (α₁ - 1) := by
        rw [max_eq_right h1x.le]
        exact Real.rpow_le_rpow h1x.le h1x_le (by linarith)
      have hcomb : (1 + σ) ^ (1 - (α₁ + α₂)) * (1 + σ) ^ (α₂ - 1)
          = (1 + σ) ^ (-(a + (α₁ - a))) := by
        rw [← Real.rpow_add (by linarith : (0 : ℝ) < 1 + σ)]
        congr 1
        ring
      unfold oneAtomIntegrand
      calc (eulerBeta α₁ α₂)⁻¹ * σ ^ (a - 1) * (1 + σ) ^ (1 - (α₁ + α₂)) *
            ((max 0 (x + σ)) ^ (α₂ - 1) * (max 0 (1 - x)) ^ (α₁ - 1))
          ≤ (eulerBeta α₁ α₂)⁻¹ * σ ^ (a - 1) * (1 + σ) ^ (1 - (α₁ + α₂)) *
            ((1 + σ) ^ (α₂ - 1) * (1 + R) ^ (α₁ - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hp1 hp2 (by positivity) (by positivity)
        _ = (eulerBeta α₁ α₂)⁻¹ * (1 + R) ^ (α₁ - 1) *
              (σ ^ (a - 1) * ((1 + σ) ^ (1 - (α₁ + α₂)) * (1 + σ) ^ (α₂ - 1))) := by ring
        _ = (eulerBeta α₁ α₂)⁻¹ * (1 + R) ^ (α₁ - 1) *
              (σ ^ (a - 1) * (1 + σ) ^ (-(a + (α₁ - a)))) := by rw [hcomb]
    · rw [oneAtomIntegrand_eq_zero_of_le_neg h₂ α₁ a x (not_lt.1 hlt2)]
      have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos (by linarith) (by linarith)
      positivity
  · rw [oneAtomIntegrand_eq_zero_of_ge_one h₁ α₂ a (not_lt.1 hlt1) σ]
    have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos (by linarith) (by linarith)
    positivity

private lemma oneAtomKernel_eq_integral_Ioi {α₁ α₂ : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (a x : ℝ) :
    oneAtomKernel α₁ α₂ a x = ∫ σ in Ioi (0 : ℝ), oneAtomIntegrand α₁ α₂ a x σ := by
  by_cases hx : x < 1
  · simp only [oneAtomKernel, hx, ↓reduceIte]
    have hind : ∀ σ ∈ Ioi (0 : ℝ),
        oneAtomIntegrand α₁ α₂ a x σ
          = Set.indicator (Ioi (max 0 (-x)))
              (fun s : ℝ => s ^ (a - 1) * eulerKernel α₁ α₂ (-s) 1 x) σ := by
      intro σ hσ
      have hσ0 : 0 < σ := hσ
      by_cases hgt : max 0 (-x) < σ
      · have hgt' : -x < σ := (max_lt_iff.1 hgt).2
        rw [Set.indicator_of_mem hgt, oneAtomIntegrand_eq_eulerKernel hx hgt']
      · simp only [Set.indicator, mem_Ioi, hgt, ↓reduceIte]
        have hle : σ ≤ -x := by
          by_contra hcon
          exact hgt (max_lt hσ0 (not_le.1 hcon))
        exact oneAtomIntegrand_eq_zero_of_le_neg h₂ α₁ a x hle
    rw [setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hind,
      MeasureTheory.integral_indicator (measurableSet_Ioi : MeasurableSet (Ioi (max 0 (-x)))),
      Measure.restrict_restrict (measurableSet_Ioi : MeasurableSet (Ioi (max 0 (-x)))),
      Set.inter_eq_left.2 (Ioi_subset_Ioi (le_max_left 0 (-x)))]
  · simp only [oneAtomKernel, hx, ↓reduceIte]
    have hzero : ∀ σ ∈ Ioi (0 : ℝ), oneAtomIntegrand α₁ α₂ a x σ = 0 :=
      fun σ _ => oneAtomIntegrand_eq_zero_of_ge_one h₁ α₂ a (not_lt.1 hx) σ
    rw [setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hzero,
      integral_zero]

/-- The unsubtracted one-atom kernel `K_a` is continuous on the entire real line when
`1 < α₁`, `1 < α₂`, and `0 < a < α₁`. -/
theorem continuous_oneAtomKernel {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (ha0 : 0 < a) (haα : a < α₁) :
    Continuous (oneAtomKernel α₁ α₂ a) := by
  have heq : oneAtomKernel α₁ α₂ a =
      fun x : ℝ => ∫ σ in Ioi (0 : ℝ), oneAtomIntegrand α₁ α₂ a x σ :=
    funext (oneAtomKernel_eq_integral_Ioi h₁ h₂ a)
  rw [heq, continuous_iff_continuousAt]
  intro x₀
  set R : ℝ := |x₀| + 1
  have hR0 : 0 ≤ R := by positivity
  set bound : ℝ → ℝ := fun σ =>
    (eulerBeta α₁ α₂)⁻¹ * (1 + R) ^ (α₁ - 1) *
      (σ ^ (a - 1) * (1 + σ) ^ (-(a + (α₁ - a))))
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_rpow_mul_one_add_rpow ha0 (sub_pos.2 haα)).const_mul _
  refine MeasureTheory.continuousAt_of_dominated
    (bound := bound)
    (Eventually.of_forall fun x =>
      (measurable_oneAtomIntegrand_sigma α₁ α₂ a x).aestronglyMeasurable)
    ?_ hbound_int
    (Eventually.of_forall fun σ => (continuous_oneAtomIntegrand_x h₁ h₂ a σ).continuousAt)
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  have hxR : |x| ≤ R := by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h1 := abs_sub_abs_le_abs_sub x x₀
    linarith [abs_abs x, abs_abs x₀]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
  rw [Real.norm_of_nonneg (oneAtomIntegrand_nonneg h₁ h₂ a x hσ)]
  exact oneAtomIntegrand_le_majorant h₁ h₂ a hxR hR0 hσ

/-- The subtracted one-atom datum `G_a` is continuous on the entire real line when
`1 < α₁`, `1 < α₂`, and `0 < a < α₁`. -/
theorem continuous_cornerDatum {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (ha0 : 0 < a) (haα : a < α₁) (D : ℕ) :
    Continuous (cornerDatum α₁ α₂ a D) :=
  (continuous_oneAtomKernel h₁ h₂ ha0 haα).sub (Polynomial.continuous _)

theorem measurable_cornerDatum {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (ha0 : 0 < a) (haα : a < α₁) (D : ℕ) :
    Measurable (cornerDatum α₁ α₂ a D) :=
  (continuous_cornerDatum h₁ h₂ ha0 haα D).measurable

theorem continuousOn_cornerDatum_Ioi {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (ha0 : 0 < a) (haα : a < α₁) (D : ℕ) :
    ContinuousOn (cornerDatum α₁ α₂ a D) (Ioi 0) :=
  (continuous_cornerDatum h₁ h₂ ha0 haα D).continuousOn

/-- At the origin `K_a(0) = P_a(0)`, so `G_a(0) = 0`. -/
theorem cornerDatum_zero {α₁ α₂ a : ℝ} (_h₁ : 0 < α₁) (_h₂ : 0 < α₂)
    (_haα : a < α₁) (_hDa : 0 < a + α₂ - 1) (D : ℕ) :
    cornerDatum α₁ α₂ a D 0 = 0 := by
  have hK0 : oneAtomKernel α₁ α₂ a 0 =
      (eulerBeta α₁ α₂)⁻¹ * eulerBeta (a + α₂ - 1) (α₁ - a) := by
    have h01 : (0 : ℝ) < 1 := one_pos
    simp only [oneAtomKernel, h01, ↓reduceIte, neg_zero, max_self]
    have hcong : ∀ σ ∈ Ioi (0 : ℝ),
        σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 0
          = (eulerBeta α₁ α₂)⁻¹ *
              (σ ^ ((a + α₂ - 1) - 1) * (1 + σ) ^ (-((a + α₂ - 1) + (α₁ - a)))) := by
      intro σ hσ
      have hσ0 : 0 < σ := hσ
      unfold eulerKernel
      rw [show (0 : ℝ) - -σ = σ from by ring, show (1 : ℝ) - 0 = 1 from by ring,
        show (1 : ℝ) - -σ = 1 + σ from by ring, Real.one_rpow, mul_one]
      have hpow : σ ^ (a - 1) * σ ^ (α₂ - 1) = σ ^ ((a + α₂ - 1) - 1) := by
        rw [← Real.rpow_add hσ0]
        congr 1
        ring
      have hexp : (1 - (α₁ + α₂) : ℝ) = -((a + α₂ - 1) + (α₁ - a)) := by ring
      rw [hexp]
      calc σ ^ (a - 1) * ((eulerBeta α₁ α₂)⁻¹ * σ ^ (α₂ - 1) *
              (1 + σ) ^ (-((a + α₂ - 1) + (α₁ - a))))
          = (eulerBeta α₁ α₂)⁻¹ * ((σ ^ (a - 1) * σ ^ (α₂ - 1)) *
              (1 + σ) ^ (-((a + α₂ - 1) + (α₁ - a)))) := by ring
        _ = (eulerBeta α₁ α₂)⁻¹ * (σ ^ ((a + α₂ - 1) - 1) *
              (1 + σ) ^ (-((a + α₂ - 1) + (α₁ - a)))) := by rw [hpow]
    rw [setIntegral_congr_fun measurableSet_Ioi hcong, integral_const_mul,
      integral_Ioi_rpow_mul_add_rpow (a + α₂ - 1) (α₁ - a) one_pos, Real.one_rpow, mul_one]
  have hP0 : Polynomial.eval 0 (cornerPoly α₁ α₂ a D) =
      (eulerBeta α₁ α₂)⁻¹ * eulerBeta (a + α₂ - 1) (α₁ - a) := by
    rw [eval_cornerPoly,
      Finset.sum_eq_single (0 : ℕ)
        (fun j _ hj => by rw [zero_pow hj, mul_zero])
        (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos D)) h)]
    simp [cornerPolyCoeff, gbinom]
  rw [cornerDatum, hK0, hP0, sub_self]

/-- **Large-argument tail bound for `G_a`.**  When `1 < α₁`, `1 < α₂`, `0 < a < α₁`, and
`a - 1 ≤ D`, there is `C ≥ 0` such that `|G_a(x)| ≤ C |x|^D` for all `|x| ≥ 1`. -/
theorem exists_abs_cornerDatum_large {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (_ha0 : 0 < a) (haα : a < α₁) {D : ℕ} (haD : a - 1 ≤ (D : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ |x| →
      |cornerDatum α₁ α₂ a D x| ≤ C * |x| ^ (D : ℝ) := by
  have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos (by linarith) (by linarith)
  set CK : ℝ := (eulerBeta α₁ α₂)⁻¹ * 2 ^ (α₁ - 1) / (α₁ - a)
  set CP : ℝ := ∑ j ∈ Finset.range (D + 1), |cornerPolyCoeff α₁ α₂ a j|
  have hCK0 : 0 ≤ CK := by
    have : 0 < α₁ - a := by linarith
    positivity
  have hCP0 : 0 ≤ CP := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨CK + CP, add_nonneg hCK0 hCP0, fun x hx => ?_⟩
  have hx0 : 0 < |x| := lt_of_lt_of_le one_pos hx
  have hK_le : |oneAtomKernel α₁ α₂ a x| ≤ CK * |x| ^ (D : ℝ) := by
    by_cases hxlt : x < 1
    · rcases le_or_gt 0 x with hxnn | hxneg
      · exfalso
        rw [abs_of_nonneg hxnn] at hx
        linarith
      · have habsx : -x = |x| := (abs_of_neg hxneg).symm
        have hmax : max 0 (-x) = |x| := by
          rw [habsx, max_eq_right hx0.le]
        simp only [oneAtomKernel, hxlt, ↓reduceIte, hmax]
        have h1x_pos : 0 < 1 - x := by linarith
        have h1x_le : 1 - x ≤ 2 * |x| := by linarith
        have h1x_pow : (1 - x) ^ (α₁ - 1) ≤ 2 ^ (α₁ - 1) * |x| ^ (α₁ - 1) := by
          calc (1 - x) ^ (α₁ - 1) ≤ (2 * |x|) ^ (α₁ - 1) :=
                Real.rpow_le_rpow h1x_pos.le h1x_le (by linarith)
            _ = 2 ^ (α₁ - 1) * |x| ^ (α₁ - 1) :=
                Real.mul_rpow (by norm_num) hx0.le
        have hmaj_int : IntegrableOn
            (fun σ : ℝ => (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |x| ^ (α₁ - 1)) *
              σ ^ (a - 1 - α₁)) (Ioi |x|) :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) hx0).const_mul _
        have hf_meas : AEStronglyMeasurable
            (fun σ : ℝ => σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 x)
            (volume.restrict (Ioi |x|)) := by
          unfold eulerKernel
          exact (by fun_prop : Measurable _).aestronglyMeasurable
        have hfg : ∀ σ ∈ Ioi |x|,
            0 ≤ σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 x ∧
              σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 x
                ≤ (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |x| ^ (α₁ - 1)) *
                    σ ^ (a - 1 - α₁) := by
          intro σ hσ
          have hσx : |x| < σ := hσ
          have hσ0 : 0 < σ := lt_trans hx0 hσx
          have hxσ : 0 < x + σ := by linarith
          have hnn : 0 ≤ σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 x :=
            mul_nonneg (Real.rpow_nonneg hσ0.le _)
              (eulerKernel_nonneg (by linarith) (by linarith) (by linarith)
                ⟨by linarith, hxlt⟩)
          refine ⟨hnn, ?_⟩
          have hp1 : (x - -σ) ^ (α₂ - 1) ≤ (1 + σ) ^ (α₂ - 1) := by
            rw [show x - -σ = x + σ from by ring]
            exact Real.rpow_le_rpow hxσ.le (by linarith) (by linarith)
          have hp2 : (1 + σ) ^ (α₂ - 1) * (1 - -σ) ^ (1 - (α₁ + α₂)) ≤ σ ^ (-α₁) := by
            rw [show (1 : ℝ) - -σ = 1 + σ from by ring,
              ← Real.rpow_add (by linarith : (0 : ℝ) < 1 + σ),
              show (α₂ - 1) + (1 - (α₁ + α₂)) = -α₁ from by ring]
            exact Real.rpow_le_rpow_of_nonpos hσ0 (by linarith) (by linarith)
          have hp3 : σ ^ (a - 1) * σ ^ (-α₁) = σ ^ (a - 1 - α₁) := by
            rw [← Real.rpow_add hσ0]
            congr 1
          unfold eulerKernel
          calc σ ^ (a - 1) * ((eulerBeta α₁ α₂)⁻¹ *
                ((x - -σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) * (1 - -σ) ^ (1 - (α₁ + α₂)))
              = (eulerBeta α₁ α₂)⁻¹ * (1 - x) ^ (α₁ - 1) * σ ^ (a - 1) *
                  ((x - -σ) ^ (α₂ - 1) * (1 - -σ) ^ (1 - (α₁ + α₂))) := by ring
            _ ≤ (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |x| ^ (α₁ - 1)) * σ ^ (a - 1) *
                  ((1 + σ) ^ (α₂ - 1) * (1 - -σ) ^ (1 - (α₁ + α₂))) := by
                refine mul_le_mul ?_
                  (mul_le_mul_of_nonneg_right hp1 (by rw [show (1 : ℝ) - -σ = 1 + σ from by ring]; positivity))
                  (by rw [show x - -σ = x + σ from by ring, show (1 : ℝ) - -σ = 1 + σ from by ring]; positivity)
                  (by positivity)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1x_pow (inv_nonneg.2 hB.le))
                  (Real.rpow_nonneg hσ0.le _)
            _ ≤ (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |x| ^ (α₁ - 1)) * σ ^ (a - 1) *
                  σ ^ (-α₁) := by
                exact mul_le_mul_of_nonneg_left hp2 (by positivity)
            _ = (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |x| ^ (α₁ - 1)) *
                  (σ ^ (a - 1) * σ ^ (-α₁)) := by ring
            _ = (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |x| ^ (α₁ - 1)) *
                  σ ^ (a - 1 - α₁) := by rw [hp3]
        have hint_nn : 0 ≤ ∫ σ in Ioi |x|, σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 x :=
          setIntegral_nonneg measurableSet_Ioi fun σ hσ => (hfg σ hσ).1
        rw [abs_of_nonneg hint_nn]
        have hmono := setIntegral_mono_subset measurableSet_Ioi measurableSet_Ioi Subset.rfl
          hf_meas hmaj_int hfg (fun σ hσ => by
            have hσ0 : 0 < σ := lt_trans hx0 hσ
            positivity)
        refine hmono.trans ?_
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx0,
          show a - 1 - α₁ + 1 = -(α₁ - a) from by ring, neg_div_neg_eq]
        have hxpow : |x| ^ (α₁ - 1) * |x| ^ (-(α₁ - a)) = |x| ^ (a - 1) := by
          rw [← Real.rpow_add hx0]
          congr 1
          ring
        have hxD : |x| ^ (a - 1) ≤ |x| ^ (D : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx haD
        calc (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |x| ^ (α₁ - 1)) *
              (|x| ^ (-(α₁ - a)) / (α₁ - a))
            = CK * (|x| ^ (α₁ - 1) * |x| ^ (-(α₁ - a))) := by
                simp only [CK]; ring
          _ = CK * |x| ^ (a - 1) := by rw [hxpow]
          _ ≤ CK * |x| ^ (D : ℝ) := mul_le_mul_of_nonneg_left hxD hCK0
    · simp only [oneAtomKernel, hxlt, ↓reduceIte, abs_zero]
      exact mul_nonneg hCK0 (Real.rpow_nonneg hx0.le _)
  have hP_le : |Polynomial.eval x (cornerPoly α₁ α₂ a D)| ≤ CP * |x| ^ (D : ℝ) := by
    rw [eval_cornerPoly]
    calc |∑ j ∈ Finset.range (D + 1), cornerPolyCoeff α₁ α₂ a j * x ^ j|
        ≤ ∑ j ∈ Finset.range (D + 1), |cornerPolyCoeff α₁ α₂ a j * x ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (D + 1), |cornerPolyCoeff α₁ α₂ a j| * |x| ^ (D : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjD : (j : ℝ) ≤ (D : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          rw [abs_mul, abs_pow, ← Real.rpow_natCast |x| j]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx hjD) (abs_nonneg _)
      _ = CP * |x| ^ (D : ℝ) := by rw [← Finset.sum_mul]
  calc |cornerDatum α₁ α₂ a D x|
      = |oneAtomKernel α₁ α₂ a x - Polynomial.eval x (cornerPoly α₁ α₂ a D)| := rfl
    _ ≤ |oneAtomKernel α₁ α₂ a x| + |Polynomial.eval x (cornerPoly α₁ α₂ a D)| :=
        abs_sub _ _
    _ ≤ CK * |x| ^ (D : ℝ) + CP * |x| ^ (D : ℝ) := add_le_add hK_le hP_le
    _ = (CK + CP) * |x| ^ (D : ℝ) := by ring

private lemma mul_sub_triangle_sum (D : ℕ) (A B : ℝ) (aSeq bSeq : ℕ → ℝ) :
    A * B - (∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1), aSeq (j - p) * bSeq p)
      = (A - ∑ q ∈ Finset.range (D + 1), aSeq q) * B
        + (∑ q ∈ Finset.range (D + 1), aSeq q) * (B - ∑ p ∈ Finset.range (D + 1), bSeq p)
        + ∑ qp ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
            (fun qp => D < qp.1 + qp.2), aSeq qp.1 * bSeq qp.2 := by
  set SA : ℝ := ∑ q ∈ Finset.range (D + 1), aSeq q
  set SB : ℝ := ∑ p ∈ Finset.range (D + 1), bSeq p
  have hprod : SA * SB =
      ∑ qp ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), aSeq qp.1 * bSeq qp.2 := by
    simp only [SA, SB, Finset.sum_mul_sum, Finset.sum_product]
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (s := Finset.range (D + 1) ×ˢ Finset.range (D + 1))
    (p := fun qp : ℕ × ℕ => qp.1 + qp.2 ≤ D)
    (f := fun qp : ℕ × ℕ => aSeq qp.1 * bSeq qp.2)).symm
  have hnot : (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
      (fun qp : ℕ × ℕ => ¬ (qp.1 + qp.2 ≤ D))
      = (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
          (fun qp : ℕ × ℕ => D < qp.1 + qp.2) := by
    ext qp
    simp only [Finset.mem_filter, not_le]
  rw [hnot] at hsplit
  have htri : ∑ qp ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
        (fun qp : ℕ × ℕ => qp.1 + qp.2 ≤ D), aSeq qp.1 * bSeq qp.2
      = ∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1), aSeq (j - p) * bSeq p := by
    rw [Finset.sum_sigma' (Finset.range (D + 1)) (fun j => Finset.range (j + 1))]
    refine Finset.sum_nbij'
      (fun qp : ℕ × ℕ => (⟨qp.1 + qp.2, qp.2⟩ : Σ _ : ℕ, ℕ))
      (fun s : Σ _ : ℕ, ℕ => (s.1 - s.2, s.2))
      ?_ ?_ ?_ ?_ ?_
    · intro qp hqp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hqp
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro qp _
      exact Prod.ext (by dsimp; omega) rfl
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · intro qp _
      dsimp
      rw [Nat.add_sub_cancel]
  linarith [hprod, hsplit, htri]

private noncomputable def kNear (α₁ α₂ a x : ℝ) : ℝ :=
  ∫ σ in Ioc (max 0 (-x)) (2 * |x|),
    σ ^ (a - 1) * ((x + σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) * (1 + σ) ^ (1 - (α₁ + α₂))

private noncomputable def kFar (α₁ α₂ a x : ℝ) : ℝ :=
  ∫ σ in Ioi (2 * |x|),
    σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
      ((1 - x) ^ (α₁ - 1) * (1 + x / σ) ^ (α₂ - 1))

private lemma mul_oneAtomKernel_split {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (ha0 : 0 < a) (haα : a < α₁) {x : ℝ} (hx0 : 0 < |x|) (hx : |x| ≤ 1 / 4) :
    eulerBeta α₁ α₂ * oneAtomKernel α₁ α₂ a x = kNear α₁ α₂ a x + kFar α₁ α₂ a x := by
  have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos (by linarith) (by linarith)
  have hx1 : x < 1 := lt_of_le_of_lt (le_abs_self x) (by linarith)
  have hmax_le : max 0 (-x) ≤ 2 * |x| :=
    max_le (by positivity) (by linarith [neg_le_abs x])
  simp only [oneAtomKernel, hx1, ↓reduceIte]
  rw [← integral_const_mul (eulerBeta α₁ α₂)
    (fun σ : ℝ => σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 x)]
  set g : ℝ → ℝ := fun σ =>
    σ ^ (a - 1) * ((x + σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) * (1 + σ) ^ (1 - (α₁ + α₂))
  have hcong0 : ∀ σ ∈ Ioi (max 0 (-x)),
      eulerBeta α₁ α₂ * (σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 x) = g σ := by
    intro σ _
    dsimp only [g, eulerKernel]
    rw [show x - -σ = x + σ from by ring, show (1 : ℝ) - -σ = 1 + σ from by ring]
    calc eulerBeta α₁ α₂ *
          (σ ^ (a - 1) * ((eulerBeta α₁ α₂)⁻¹ *
            ((x + σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) * (1 + σ) ^ (1 - (α₁ + α₂))))
        = (eulerBeta α₁ α₂ * (eulerBeta α₁ α₂)⁻¹) *
            (σ ^ (a - 1) * ((x + σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) *
              (1 + σ) ^ (1 - (α₁ + α₂))) := by ring
      _ = σ ^ (a - 1) * ((x + σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) *
            (1 + σ) ^ (1 - (α₁ + α₂)) := by rw [mul_inv_cancel₀ hB.ne', one_mul]
  rw [setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (max 0 (-x)))) hcong0]
  have hg_int : IntegrableOn g (Ioi (max 0 (-x))) := by
    have hmaj : IntegrableOn
        (fun σ : ℝ => 2 ^ (α₁ - 1) * (σ ^ (a - 1) * (1 + σ) ^ (-(a + (α₁ - a)))))
        (Ioi (max 0 (-x))) :=
      IntegrableOn.mono_set
        ((integrableOn_rpow_mul_one_add_rpow ha0 (sub_pos.2 haα)).const_mul _)
        (Ioi_subset_Ioi (le_max_left 0 (-x)))
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (max 0 (-x)))) :=
      (by simp only [g]; fun_prop : Measurable g).aestronglyMeasurable
    refine hmaj.mono' hg_meas
      ((ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (max 0 (-x))))).mono fun σ hσ => ?_)
    have hσlt : max 0 (-x) < σ := hσ
    have hσ0 : 0 < σ := lt_of_le_of_lt (le_max_left 0 (-x)) hσlt
    have hxσ : 0 < x + σ := by linarith [(max_lt_iff.1 hσlt).2]
    have h1x : 0 < 1 - x := by linarith
    have h1x_le : 1 - x ≤ 2 := by linarith [neg_abs_le x]
    have hnn : 0 ≤ g σ := by simp only [g]; positivity
    rw [Real.norm_of_nonneg hnn]
    have hp1 : (x + σ) ^ (α₂ - 1) ≤ (1 + σ) ^ (α₂ - 1) :=
      Real.rpow_le_rpow hxσ.le (by linarith) (by linarith)
    have hp2 : (1 - x) ^ (α₁ - 1) ≤ 2 ^ (α₁ - 1) :=
      Real.rpow_le_rpow h1x.le h1x_le (by linarith)
    have hcomb : (1 + σ) ^ (α₂ - 1) * (1 + σ) ^ (1 - (α₁ + α₂))
        = (1 + σ) ^ (-(a + (α₁ - a))) := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < 1 + σ)]
      congr 1
      ring
    simp only [g]
    calc σ ^ (a - 1) * ((x + σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) *
          (1 + σ) ^ (1 - (α₁ + α₂))
        ≤ σ ^ (a - 1) * ((1 + σ) ^ (α₂ - 1) * 2 ^ (α₁ - 1)) *
          (1 + σ) ^ (1 - (α₁ + α₂)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul hp1 hp2 (by positivity) (by positivity))
                (Real.rpow_nonneg hσ0.le _))
              (by positivity)
      _ = 2 ^ (α₁ - 1) * (σ ^ (a - 1) * ((1 + σ) ^ (α₂ - 1) *
            (1 + σ) ^ (1 - (α₁ + α₂)))) := by ring
      _ = 2 ^ (α₁ - 1) * (σ ^ (a - 1) * (1 + σ) ^ (-(a + (α₁ - a)))) := by rw [hcomb]
  have hunion : Ioc (max 0 (-x)) (2 * |x|) ∪ Ioi (2 * |x|) = Ioi (max 0 (-x)) :=
    Ioc_union_Ioi_eq_Ioi hmax_le
  rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same
    (measurableSet_Ioi : MeasurableSet (Ioi (2 * |x|)))
    (hg_int.mono_set (by rw [← hunion]; exact subset_union_left))
    (hg_int.mono_set (by rw [← hunion]; exact subset_union_right))]
  refine congrArg (fun z : ℝ => kNear α₁ α₂ a x + z)
    (setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (2 * |x|))) fun σ hσ => ?_)
  have hσ2 : 2 * |x| < σ := hσ
  have hσ0 : 0 < σ := lt_trans (by positivity) hσ2
  have h1div : 0 < 1 + x / σ := by
    have hgt : -(σ / 2) < x := by linarith [neg_abs_le x]
    rw [show (1 : ℝ) + x / σ = (σ + x) / σ from by field_simp]
    exact div_pos (by linarith) hσ0
  have hxσ_eq : (x + σ) ^ (α₂ - 1) = σ ^ (α₂ - 1) * (1 + x / σ) ^ (α₂ - 1) := by
    rw [show x + σ = σ * (1 + x / σ) from by field_simp; ring,
      Real.mul_rpow hσ0.le h1div.le]
  have hpow : σ ^ (a - 1) * σ ^ (α₂ - 1) = σ ^ (a + α₂ - 2) := by
    rw [← Real.rpow_add hσ0]
    congr 1
    ring
  simp only [g]
  rw [hxσ_eq]
  calc σ ^ (a - 1) * (σ ^ (α₂ - 1) * (1 + x / σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) *
        (1 + σ) ^ (1 - (α₁ + α₂))
      = (σ ^ (a - 1) * σ ^ (α₂ - 1)) * (1 + σ) ^ (1 - (α₁ + α₂)) *
          ((1 - x) ^ (α₁ - 1) * (1 + x / σ) ^ (α₂ - 1)) := by ring
    _ = σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
          ((1 - x) ^ (α₁ - 1) * (1 + x / σ) ^ (α₂ - 1)) := by rw [hpow]

private lemma abs_kNear_le {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂) (ha0 : 0 < a)
    {x : ℝ} (hx0 : 0 < |x|) (hx : |x| ≤ 1 / 4) :
    |kNear α₁ α₂ a x|
      ≤ (2 ^ (α₁ - 1) * 3 ^ (α₂ - 1) * 2 ^ a / a) * |x| ^ (a + α₂ - 1) := by
  have hx1 : x < 1 := lt_of_le_of_lt (le_abs_self x) (by linarith)
  have h2x : 0 < 2 * |x| := by positivity
  set C : ℝ := 2 ^ (α₁ - 1) * (3 * |x|) ^ (α₂ - 1)
  have hC0 : 0 ≤ C := by positivity
  have hmaj_int : IntegrableOn (fun σ : ℝ => C * σ ^ (a - 1)) (Ioc (0 : ℝ) (2 * |x|)) := by
    have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2 * |x|)
      (r := a - 1) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2x.le] at hi
    exact hi.const_mul C
  have hsub : Ioc (max 0 (-x)) (2 * |x|) ⊆ Ioc (0 : ℝ) (2 * |x|) :=
    fun σ hσ => ⟨lt_of_le_of_lt (le_max_left 0 (-x)) hσ.1, hσ.2⟩
  have hf_meas : AEStronglyMeasurable
      (fun σ : ℝ => σ ^ (a - 1) * ((x + σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) *
        (1 + σ) ^ (1 - (α₁ + α₂)))
      (volume.restrict (Ioc (max 0 (-x)) (2 * |x|))) :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  have hfg : ∀ σ ∈ Ioc (max 0 (-x)) (2 * |x|),
      0 ≤ σ ^ (a - 1) * ((x + σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) *
          (1 + σ) ^ (1 - (α₁ + α₂)) ∧
        σ ^ (a - 1) * ((x + σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) *
          (1 + σ) ^ (1 - (α₁ + α₂)) ≤ C * σ ^ (a - 1) := by
    intro σ hσ
    have hσlt : max 0 (-x) < σ := hσ.1
    have hσ0 : 0 < σ := lt_of_le_of_lt (le_max_left 0 (-x)) hσlt
    have hxσ : 0 < x + σ := by linarith [(max_lt_iff.1 hσlt).2]
    have h1x : 0 < 1 - x := by linarith
    refine ⟨by positivity, ?_⟩
    have hp1 : (x + σ) ^ (α₂ - 1) ≤ (3 * |x|) ^ (α₂ - 1) :=
      Real.rpow_le_rpow hxσ.le (by linarith [le_abs_self x, hσ.2]) (by linarith)
    have hp2 : (1 - x) ^ (α₁ - 1) ≤ 2 ^ (α₁ - 1) :=
      Real.rpow_le_rpow h1x.le (by linarith [neg_abs_le x]) (by linarith)
    have hp3 : (1 + σ) ^ (1 - (α₁ + α₂)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc σ ^ (a - 1) * ((x + σ) ^ (α₂ - 1) * (1 - x) ^ (α₁ - 1)) *
          (1 + σ) ^ (1 - (α₁ + α₂))
        ≤ σ ^ (a - 1) * ((3 * |x|) ^ (α₂ - 1) * 2 ^ (α₁ - 1)) * 1 := by
          refine mul_le_mul ?_ hp3 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hp1 hp2 (by positivity) (by positivity))
            (Real.rpow_nonneg hσ0.le _)
      _ = C * σ ^ (a - 1) := by simp only [C]; ring
  have hnn : 0 ≤ kNear α₁ α₂ a x :=
    setIntegral_nonneg measurableSet_Ioc fun σ hσ => (hfg σ hσ).1
  rw [abs_of_nonneg hnn]
  have hmono := setIntegral_mono_subset measurableSet_Ioc measurableSet_Ioc hsub
    hf_meas hmaj_int hfg (fun σ hσ => mul_nonneg hC0 (Real.rpow_nonneg hσ.1.le _))
  refine hmono.trans_eq ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le h2x.le,
    integral_rpow (Or.inl (by linarith : -1 < a - 1)),
    show a - 1 + 1 = a from by ring, Real.zero_rpow ha0.ne', sub_zero]
  simp only [C]
  rw [Real.mul_rpow (by norm_num) hx0.le, Real.mul_rpow (by norm_num) hx0.le]
  have hxpow : |x| ^ (α₂ - 1) * |x| ^ a = |x| ^ (a + α₂ - 1) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  calc 2 ^ (α₁ - 1) * (3 ^ (α₂ - 1) * |x| ^ (α₂ - 1)) * ((2 ^ a * |x| ^ a) / a)
      = (2 ^ (α₁ - 1) * 3 ^ (α₂ - 1) * 2 ^ a / a) * (|x| ^ (α₂ - 1) * |x| ^ a) := by ring
    _ = (2 ^ (α₁ - 1) * 3 ^ (α₂ - 1) * 2 ^ a / a) * |x| ^ (a + α₂ - 1) := by rw [hxpow]

private noncomputable def pNear (α₁ α₂ a : ℝ) (D : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
    gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j *
      ∫ σ in Ioc (0 : ℝ) (2 * |x|), σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂))

private noncomputable def pFar (α₁ α₂ a : ℝ) (D : ℕ) (x : ℝ) : ℝ :=
  ∫ σ in Ioi (2 * |x|),
    σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
      (∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
        (gbinom (α₁ - 1) (j - p) * (-x) ^ (j - p)) * (gbinom (α₂ - 1) p * (x / σ) ^ p))

private lemma mul_cornerPoly_split {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (haα : a < α₁) {D : ℕ} (hDa : (D : ℝ) < a + α₂ - 1) {x : ℝ} (hx0 : 0 < |x|) :
    eulerBeta α₁ α₂ * Polynomial.eval x (cornerPoly α₁ α₂ a D)
      = pNear α₁ α₂ a D x + pFar α₁ α₂ a D x := by
  have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos (by linarith) (by linarith)
  have h2x : 0 ≤ 2 * |x| := by positivity
  have hunion : Ioc (0 : ℝ) (2 * |x|) ∪ Ioi (2 * |x|) = Ioi (0 : ℝ) :=
    Ioc_union_Ioi_eq_Ioi h2x
  rw [eval_cornerPoly, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (D + 1),
      eulerBeta α₁ α₂ * (cornerPolyCoeff α₁ α₂ a j * x ^ j)
        = (∑ p ∈ Finset.range (j + 1),
            gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j *
              ∫ σ in Ioc (0 : ℝ) (2 * |x|),
                σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂)))
          + ∫ σ in Ioi (2 * |x|),
              ∑ p ∈ Finset.range (j + 1),
                σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
                  ((gbinom (α₁ - 1) (j - p) * (-x) ^ (j - p)) *
                    (gbinom (α₂ - 1) p * (x / σ) ^ p)) := by
    intro j hj
    have hjD : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hcoeff : eulerBeta α₁ α₂ * (cornerPolyCoeff α₁ α₂ a j * x ^ j)
        = ∑ p ∈ Finset.range (j + 1),
            gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j *
              eulerBeta (a + α₂ - 1 - (p : ℝ)) (α₁ - a + (p : ℝ)) := by
      dsimp only [cornerPolyCoeff]
      rw [← mul_assoc (eulerBeta α₁ α₂), ← mul_assoc (eulerBeta α₁ α₂),
        mul_inv_cancel₀ hB.ne', one_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hcoeff]
    have hp_int : ∀ p ∈ Finset.range (j + 1),
        IntegrableOn
          (fun σ : ℝ => σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂)))
          (Ioi (0 : ℝ)) := by
      intro p hp
      have hpD : (p : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)) hjD
      have hu : 0 < a + α₂ - 1 - (p : ℝ) := by linarith
      have hv : 0 < α₁ - a + (p : ℝ) := by
        have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        linarith
      have hi := integrableOn_rpow_mul_one_add_rpow hu hv
      refine hi.congr_fun (fun σ _ => ?_) measurableSet_Ioi
      rw [show (a + α₂ - 1 - (p : ℝ)) - 1 = a + α₂ - 2 - (p : ℝ) from by ring,
        show -((a + α₂ - 1 - (p : ℝ)) + (α₁ - a + (p : ℝ))) = 1 - (α₁ + α₂) from by ring]
    have hp_split : ∀ p ∈ Finset.range (j + 1),
        gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j *
          eulerBeta (a + α₂ - 1 - (p : ℝ)) (α₁ - a + (p : ℝ))
          = gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j *
              (∫ σ in Ioc (0 : ℝ) (2 * |x|),
                σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂)))
            + ∫ σ in Ioi (2 * |x|),
                σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
                  ((gbinom (α₁ - 1) (j - p) * (-x) ^ (j - p)) *
                    (gbinom (α₂ - 1) p * (x / σ) ^ p)) := by
      intro p hp
      have hpj : p ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
      have hb_eq : eulerBeta (a + α₂ - 1 - (p : ℝ)) (α₁ - a + (p : ℝ))
          = ∫ σ in Ioi (0 : ℝ),
              σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂)) := by
        have h := integral_Ioi_rpow_mul_add_rpow (a + α₂ - 1 - (p : ℝ))
          (α₁ - a + (p : ℝ)) one_pos
        rw [Real.one_rpow, mul_one] at h
        rw [← h]
        refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
        rw [show (a + α₂ - 1 - (p : ℝ)) - 1 = a + α₂ - 2 - (p : ℝ) from by ring,
          show -((a + α₂ - 1 - (p : ℝ)) + (α₁ - a + (p : ℝ))) = 1 - (α₁ + α₂) from by ring]
      have hfar_eq :
          gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j *
              (∫ σ in Ioi (2 * |x|),
                σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂)))
            = ∫ σ in Ioi (2 * |x|),
                σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
                  ((gbinom (α₁ - 1) (j - p) * (-x) ^ (j - p)) *
                    (gbinom (α₂ - 1) p * (x / σ) ^ p)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun
          (measurableSet_Ioi : MeasurableSet (Ioi (2 * |x|))) fun σ hσ => ?_
        have hσ0 : 0 < σ := lt_of_le_of_lt h2x hσ
        have hxpow : x ^ j = x ^ (j - p) * x ^ p := by
          rw [← pow_add, Nat.sub_add_cancel hpj]
        have hnegx : (-1 : ℝ) ^ (j - p) * x ^ (j - p) = (-x) ^ (j - p) := by
          rw [← mul_pow, neg_one_mul]
        have hσpow : σ ^ (a + α₂ - 2 - (p : ℝ)) = σ ^ (a + α₂ - 2) * (σ ^ p)⁻¹ := by
          rw [show a + α₂ - 2 - (p : ℝ) = (a + α₂ - 2) + (-(p : ℝ)) from by ring,
            Real.rpow_add hσ0, Real.rpow_neg hσ0.le, Real.rpow_natCast]
        rw [hxpow, hσpow, div_pow, div_eq_mul_inv]
        calc gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) *
              (x ^ (j - p) * x ^ p) *
              (σ ^ (a + α₂ - 2) * (σ ^ p)⁻¹ * (1 + σ) ^ (1 - (α₁ + α₂)))
            = σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
                ((gbinom (α₁ - 1) (j - p) * ((-1 : ℝ) ^ (j - p) * x ^ (j - p))) *
                  (gbinom (α₂ - 1) p * (x ^ p * (σ ^ p)⁻¹))) := by ring
          _ = σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
                ((gbinom (α₁ - 1) (j - p) * (-x) ^ (j - p)) *
                  (gbinom (α₂ - 1) p * (x ^ p * (σ ^ p)⁻¹))) := by rw [hnegx]
      rw [hb_eq, ← hunion,
        setIntegral_union Ioc_disjoint_Ioi_same
          (measurableSet_Ioi : MeasurableSet (Ioi (2 * |x|)))
          ((hp_int p hp).mono_set (by rw [← hunion]; exact subset_union_left))
          ((hp_int p hp).mono_set (by rw [← hunion]; exact subset_union_right)),
        mul_add, hfar_eq]
    rw [Finset.sum_congr rfl hp_split, Finset.sum_add_distrib]
    congr 1
    rw [← integral_finsetSum (Finset.range (j + 1))]
    intro p hp
    have hfar_int : IntegrableOn
        (fun σ : ℝ =>
          gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j *
            (σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂))))
        (Ioi (2 * |x|)) :=
      ((hp_int p hp).mono_set (Ioi_subset_Ioi h2x)).const_mul _
    refine IntegrableOn.congr_fun hfar_int (fun σ hσ => ?_)
      (measurableSet_Ioi : MeasurableSet (Ioi (2 * |x|)))
    have hpj : p ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    have hσ0 : 0 < σ := lt_of_le_of_lt h2x hσ
    have hxpow : x ^ j = x ^ (j - p) * x ^ p := by rw [← pow_add, Nat.sub_add_cancel hpj]
    have hnegx : (-1 : ℝ) ^ (j - p) * x ^ (j - p) = (-x) ^ (j - p) := by
      rw [← mul_pow, neg_one_mul]
    have hσpow : σ ^ (a + α₂ - 2 - (p : ℝ)) = σ ^ (a + α₂ - 2) * (σ ^ p)⁻¹ := by
      rw [show a + α₂ - 2 - (p : ℝ) = (a + α₂ - 2) + (-(p : ℝ)) from by ring,
        Real.rpow_add hσ0, Real.rpow_neg hσ0.le, Real.rpow_natCast]
    rw [hxpow, hσpow, div_pow, div_eq_mul_inv, ← hnegx]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  refine congrArg (fun z : ℝ => pNear α₁ α₂ a D x + z) ?_
  unfold pFar
  have hj_int : ∀ j ∈ Finset.range (D + 1),
      IntegrableOn
        (fun σ : ℝ => ∑ p ∈ Finset.range (j + 1),
          σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
            ((gbinom (α₁ - 1) (j - p) * (-x) ^ (j - p)) *
              (gbinom (α₂ - 1) p * (x / σ) ^ p)))
        (Ioi (2 * |x|)) := by
    intro j hj
    have hjD : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine integrable_finsetSum _ fun p hp => ?_
    have hpj : p ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    have hpD : (p : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans hpj hjD
    have hu : 0 < a + α₂ - 1 - (p : ℝ) := by linarith
    have hv : 0 < α₁ - a + (p : ℝ) := by
      have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      linarith
    have hbase : IntegrableOn _ (Ioi (2 * |x|)) :=
      ((integrableOn_rpow_mul_one_add_rpow hu hv).mono_set
        (Ioi_subset_Ioi h2x)).const_mul
          (gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j)
    refine IntegrableOn.congr_fun hbase (fun σ hσ => ?_)
      (measurableSet_Ioi : MeasurableSet (Ioi (2 * |x|)))
    have hσ0 : 0 < σ := lt_of_le_of_lt h2x hσ
    have hxpow : x ^ j = x ^ (j - p) * x ^ p := by rw [← pow_add, Nat.sub_add_cancel hpj]
    have hnegx : (-1 : ℝ) ^ (j - p) * x ^ (j - p) = (-x) ^ (j - p) := by
      rw [← mul_pow, neg_one_mul]
    have hσpow : σ ^ ((a + α₂ - 1 - (p : ℝ)) - 1) = σ ^ (a + α₂ - 2) * (σ ^ p)⁻¹ := by
      rw [show (a + α₂ - 1 - (p : ℝ)) - 1 = (a + α₂ - 2) + (-(p : ℝ)) from by ring,
        Real.rpow_add hσ0, Real.rpow_neg hσ0.le, Real.rpow_natCast]
    rw [show -((a + α₂ - 1 - (p : ℝ)) + (α₁ - a + (p : ℝ))) = 1 - (α₁ + α₂) from by ring,
      hxpow, hσpow, div_pow, div_eq_mul_inv, ← hnegx]
    ring
  rw [← integral_finsetSum _ hj_int]
  refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (2 * |x|))) fun σ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

private lemma abs_pNear_le {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    {D : ℕ} (hDa : (D : ℝ) < a + α₂ - 1) {x : ℝ} (hx0 : 0 < |x|) (hx : |x| ≤ 1 / 4) :
    |pNear α₁ α₂ a D x|
      ≤ (∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
          |gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)| *
            2 ^ (a + α₂ - 1 - (p : ℝ)) / (a + α₂ - 1 - (p : ℝ))) *
          |x| ^ (a + α₂ - 1) := by
  have h2x : 0 < 2 * |x| := by positivity
  have hx1 : |x| ≤ 1 := by linarith
  unfold pNear
  calc |∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
          gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j *
            ∫ σ in Ioc (0 : ℝ) (2 * |x|),
              σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂))|
      ≤ ∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
          |gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j *
            ∫ σ in Ioc (0 : ℝ) (2 * |x|),
              σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
          (|gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)| *
            2 ^ (a + α₂ - 1 - (p : ℝ)) / (a + α₂ - 1 - (p : ℝ))) *
              |x| ^ (a + α₂ - 1) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => ?_
        have hjD : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hpj : p ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
        have hpD : (p : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans hpj hjD
        have hupos : 0 < a + α₂ - 1 - (p : ℝ) := by linarith
        have hmaj_int : IntegrableOn
            (fun σ : ℝ => σ ^ (a + α₂ - 2 - (p : ℝ))) (Ioc (0 : ℝ) (2 * |x|)) := by
          have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2 * |x|)
            (r := a + α₂ - 2 - (p : ℝ)) (by linarith)
          rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le h2x.le] at hi
        have hf_meas : AEStronglyMeasurable
            (fun σ : ℝ => σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂)))
            (volume.restrict (Ioc (0 : ℝ) (2 * |x|))) :=
          (by fun_prop : Measurable _).aestronglyMeasurable
        have hfg : ∀ σ ∈ Ioc (0 : ℝ) (2 * |x|),
            0 ≤ σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂)) ∧
              σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂))
                ≤ σ ^ (a + α₂ - 2 - (p : ℝ)) := by
          intro σ hσ
          have hσ0 : 0 < σ := hσ.1
          have hp1 : (1 + σ) ^ (1 - (α₁ + α₂)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          refine ⟨by positivity, ?_⟩
          simpa using mul_le_mul_of_nonneg_left hp1 (Real.rpow_nonneg hσ0.le _)
        have hint_nn : 0 ≤ ∫ σ in Ioc (0 : ℝ) (2 * |x|),
            σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂)) :=
          setIntegral_nonneg measurableSet_Ioc fun σ hσ => (hfg σ hσ).1
        have hint_le : ∫ σ in Ioc (0 : ℝ) (2 * |x|),
            σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂))
              ≤ (2 * |x|) ^ (a + α₂ - 1 - (p : ℝ)) / (a + α₂ - 1 - (p : ℝ)) := by
          have hmono := setIntegral_mono_subset measurableSet_Ioc measurableSet_Ioc Subset.rfl
            hf_meas hmaj_int hfg (fun σ hσ => Real.rpow_nonneg hσ.1.le _)
          refine hmono.trans_eq ?_
          rw [← intervalIntegral.integral_of_le h2x.le,
            integral_rpow (Or.inl (by linarith : -1 < a + α₂ - 2 - (p : ℝ))),
            show a + α₂ - 2 - (p : ℝ) + 1 = a + α₂ - 1 - (p : ℝ) from by ring,
            Real.zero_rpow hupos.ne', sub_zero]
        have habs_coeff :
            |gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p) * x ^ j|
              = |gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)| * |x| ^ j := by
          rw [abs_mul, abs_pow,
            show gbinom (α₂ - 1) p * (-1 : ℝ) ^ (j - p) * gbinom (α₁ - 1) (j - p)
              = (-1 : ℝ) ^ (j - p) * (gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)) from by ring,
            abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [abs_mul, habs_coeff, abs_of_nonneg hint_nn]
        have hx_le : |x| ^ j * (2 * |x|) ^ (a + α₂ - 1 - (p : ℝ))
            ≤ 2 ^ (a + α₂ - 1 - (p : ℝ)) * |x| ^ (a + α₂ - 1) := by
          rw [Real.mul_rpow (by norm_num) hx0.le, ← Real.rpow_natCast |x| j]
          have hadd : |x| ^ (j : ℝ) * |x| ^ (a + α₂ - 1 - (p : ℝ))
              = |x| ^ ((a + α₂ - 1) + ((j : ℝ) - (p : ℝ))) := by
            rw [← Real.rpow_add hx0]
            congr 1
            ring
          have hsub_le : |x| ^ ((a + α₂ - 1) + ((j : ℝ) - (p : ℝ)))
              ≤ |x| ^ (a + α₂ - 1) := by
            rw [Real.rpow_add hx0]
            have hjp : (0 : ℝ) ≤ (j : ℝ) - (p : ℝ) := by
              have : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hpj
              linarith
            have hle1 : |x| ^ ((j : ℝ) - (p : ℝ)) ≤ 1 :=
              Real.rpow_le_one hx0.le hx1 hjp
            simpa using mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hx0.le _)
          calc |x| ^ (j : ℝ) * (2 ^ (a + α₂ - 1 - (p : ℝ)) * |x| ^ (a + α₂ - 1 - (p : ℝ)))
              = 2 ^ (a + α₂ - 1 - (p : ℝ)) *
                  (|x| ^ (j : ℝ) * |x| ^ (a + α₂ - 1 - (p : ℝ))) := by ring
            _ = 2 ^ (a + α₂ - 1 - (p : ℝ)) *
                  |x| ^ ((a + α₂ - 1) + ((j : ℝ) - (p : ℝ))) := by rw [hadd]
            _ ≤ 2 ^ (a + α₂ - 1 - (p : ℝ)) * |x| ^ (a + α₂ - 1) :=
                  mul_le_mul_of_nonneg_left hsub_le (by positivity)
        calc |gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)| * |x| ^ j *
              ∫ σ in Ioc (0 : ℝ) (2 * |x|),
                σ ^ (a + α₂ - 2 - (p : ℝ)) * (1 + σ) ^ (1 - (α₁ + α₂))
            ≤ |gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)| * |x| ^ j *
              ((2 * |x|) ^ (a + α₂ - 1 - (p : ℝ)) / (a + α₂ - 1 - (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = (|gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)| /
                (a + α₂ - 1 - (p : ℝ))) *
                (|x| ^ j * (2 * |x|) ^ (a + α₂ - 1 - (p : ℝ))) := by ring
          _ ≤ (|gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)| /
                (a + α₂ - 1 - (p : ℝ))) *
                (2 ^ (a + α₂ - 1 - (p : ℝ)) * |x| ^ (a + α₂ - 1)) :=
              mul_le_mul_of_nonneg_left hx_le (by positivity)
          _ = (|gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)| *
                2 ^ (a + α₂ - 1 - (p : ℝ)) / (a + α₂ - 1 - (p : ℝ))) *
                |x| ^ (a + α₂ - 1) := by ring
    _ = (∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
          |gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)| *
            2 ^ (a + α₂ - 1 - (p : ℝ)) / (a + α₂ - 1 - (p : ℝ))) *
          |x| ^ (a + α₂ - 1) := by
        simp_rw [← Finset.sum_mul]

private lemma exists_abs_kFar_sub_pFar_le {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (_ha0 : 0 < a) (haα : a < α₁) {D : ℕ} (hDa : (D : ℝ) < a + α₂ - 1)
    (haD1 : a + α₂ - 1 < (D : ℝ) + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < |x| → |x| ≤ 1 / 4 →
      |kFar α₁ α₂ a x - pFar α₁ α₂ a D x| ≤ C * |x| ^ (a + α₂ - 1) := by
  set θ : ℝ := a + α₂ - 1
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_binomRemainder_le D (α₁ - 1)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_binomRemainder_le D (α₂ - 1)
  set CSA : ℝ := ∑ q ∈ Finset.range (D + 1), |gbinom (α₁ - 1) q|
  have hCSA0 : 0 ≤ CSA := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Sfilt : Finset (ℕ × ℕ) :=
    (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun qp => D < qp.1 + qp.2)
  set K₁ : ℝ := C₁ * (3 / 2 : ℝ) ^ (α₂ - 1) * eulerBeta θ (α₁ - a)
  set K₂ : ℝ := CSA * C₂ * 2 ^ (θ - ((D : ℝ) + 1)) / ((D : ℝ) + 1 - θ)
  set K₃ : ℝ := ∑ qp ∈ Sfilt,
    |gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2| *
      eulerBeta (θ - (qp.2 : ℝ)) (α₁ - a + (qp.2 : ℝ))
  have hθpos : 0 < θ := lt_of_le_of_lt (Nat.cast_nonneg D) hDa
  have hB0 : 0 ≤ eulerBeta θ (α₁ - a) := (eulerBeta_pos hθpos (sub_pos.2 haα)).le
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by
    have : 0 < (D : ℝ) + 1 - θ := by linarith
    positivity
  have hK₃0 : 0 ≤ K₃ := Finset.sum_nonneg fun qp _ =>
    mul_nonneg (abs_nonneg _) (eulerBeta_nonneg _ _)
  refine ⟨K₁ + K₂ + K₃, by positivity, fun x hx0 hx => ?_⟩
  have h2x : 0 < 2 * |x| := by positivity
  have hx1 : |x| ≤ 1 := by linarith
  -- integrability of both `kFar` and `pFar` integrands on `Ioi (2 * |x|)`
  have hkFar_int : IntegrableOn
      (fun σ : ℝ => σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
        ((1 - x) ^ (α₁ - 1) * (1 + x / σ) ^ (α₂ - 1))) (Ioi (2 * |x|)) := by
    have hmaj : IntegrableOn
        (fun σ : ℝ => (2 ^ (α₁ - 1) * (3 / 2 : ℝ) ^ (α₂ - 1)) *
          (σ ^ (θ - 1) * (1 + σ) ^ (-(θ + (α₁ - a))))) (Ioi (2 * |x|)) :=
      IntegrableOn.mono_set
        ((integrableOn_rpow_mul_one_add_rpow hθpos (sub_pos.2 haα)).const_mul _)
        (Ioi_subset_Ioi h2x.le)
    have hmeas : AEStronglyMeasurable
        (fun σ : ℝ => σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
          ((1 - x) ^ (α₁ - 1) * (1 + x / σ) ^ (α₂ - 1)))
        (volume.restrict (Ioi (2 * |x|))) :=
      (by fun_prop : Measurable _).aestronglyMeasurable
    refine hmaj.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun σ hσ => ?_)
    have hσ2 : 2 * |x| < σ := hσ
    have hσ0 : 0 < σ := lt_trans h2x hσ2
    have h1x : 0 < 1 - x := by linarith [le_abs_self x]
    have hdiv : |x / σ| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hσ0, div_le_iff₀ hσ0]
      linarith
    have h1div : 0 < 1 + x / σ := by linarith [(abs_le.1 hdiv).1]
    have hnn : 0 ≤ σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
        ((1 - x) ^ (α₁ - 1) * (1 + x / σ) ^ (α₂ - 1)) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hp1 : (1 - x) ^ (α₁ - 1) ≤ 2 ^ (α₁ - 1) :=
      Real.rpow_le_rpow h1x.le (by linarith [neg_abs_le x]) (by linarith)
    have hp2 : (1 + x / σ) ^ (α₂ - 1) ≤ (3 / 2 : ℝ) ^ (α₂ - 1) :=
      Real.rpow_le_rpow h1div.le (by linarith [(abs_le.1 hdiv).2]) (by linarith)
    rw [show θ - 1 = a + α₂ - 2 from by simp only [θ]; ring,
      show -(θ + (α₁ - a)) = 1 - (α₁ + α₂) from by simp only [θ]; ring]
    calc σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
          ((1 - x) ^ (α₁ - 1) * (1 + x / σ) ^ (α₂ - 1))
        ≤ σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
          (2 ^ (α₁ - 1) * (3 / 2 : ℝ) ^ (α₂ - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hp1 hp2 (by positivity) (by positivity))
            (by positivity)
      _ = (2 ^ (α₁ - 1) * (3 / 2 : ℝ) ^ (α₂ - 1)) *
            (σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂))) := by ring
  have hp_base_int : ∀ p : ℕ, p ≤ D →
      IntegrableOn
        (fun σ : ℝ => σ ^ ((θ - (p : ℝ)) - 1) *
          (1 + σ) ^ (-((θ - (p : ℝ)) + (α₁ - a + (p : ℝ)))))
        (Ioi (0 : ℝ)) := by
    intro p hpD
    have hpDR : (p : ℝ) ≤ (D : ℝ) := by exact_mod_cast hpD
    have hu : 0 < θ - (p : ℝ) := by linarith
    have hv : 0 < α₁ - a + (p : ℝ) := by
      have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      linarith
    exact integrableOn_rpow_mul_one_add_rpow hu hv
  have hpFar_int : IntegrableOn
      (fun σ : ℝ => σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
        (∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
          (gbinom (α₁ - 1) (j - p) * (-x) ^ (j - p)) *
            (gbinom (α₂ - 1) p * (x / σ) ^ p))) (Ioi (2 * |x|)) := by
    have hrw : ∀ σ ∈ Ioi (2 * |x|),
        σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
          (∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
            (gbinom (α₁ - 1) (j - p) * (-x) ^ (j - p)) *
              (gbinom (α₂ - 1) p * (x / σ) ^ p))
        = ∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
            (gbinom (α₁ - 1) (j - p) * (-x) ^ (j - p) * gbinom (α₂ - 1) p * x ^ p) *
              (σ ^ ((θ - (p : ℝ)) - 1) *
                (1 + σ) ^ (-((θ - (p : ℝ)) + (α₁ - a + (p : ℝ))))) := by
      intro σ hσ
      have hσ0 : 0 < σ := lt_trans h2x hσ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hσpow : σ ^ ((θ - (p : ℝ)) - 1) = σ ^ (a + α₂ - 2) * (σ ^ p)⁻¹ := by
        rw [show (θ - (p : ℝ)) - 1 = (a + α₂ - 2) + (-(p : ℝ)) from by simp only [θ]; ring,
          Real.rpow_add hσ0, Real.rpow_neg hσ0.le, Real.rpow_natCast]
      rw [hσpow, show -((θ - (p : ℝ)) + (α₁ - a + (p : ℝ))) = 1 - (α₁ + α₂)
        from by simp only [θ]; ring, div_pow, div_eq_mul_inv]
      ring
    refine IntegrableOn.congr_fun
      (integrable_finsetSum _ fun j hj =>
        integrable_finsetSum _ fun p hp => ?_)
      (fun σ hσ => (hrw σ hσ).symm)
      (measurableSet_Ioi : MeasurableSet (Ioi (2 * |x|)))
    have hjD : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hpj : p ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    exact ((hp_base_int p (le_trans hpj hjD)).mono_set (Ioi_subset_Ioi h2x.le)).const_mul _
  -- combine `kFar - pFar` into a single integral and bound its norm
  unfold kFar pFar
  rw [← integral_sub hkFar_int hpFar_int, ← Real.norm_eq_abs]
  -- build integrable majorant on `Ioi (2 * |x|)`
  set maj : ℝ → ℝ := fun σ =>
    (C₁ * (3 / 2 : ℝ) ^ (α₂ - 1) * |x| ^ (D + 1)) *
      (σ ^ ((θ - ((0 : ℕ) : ℝ)) - 1) *
        (1 + σ) ^ (-((θ - ((0 : ℕ) : ℝ)) + (α₁ - a + ((0 : ℕ) : ℝ)))))
    + (CSA * C₂ * |x| ^ (D + 1)) * σ ^ (θ - 2 - (D : ℝ))
    + ∑ qp ∈ Sfilt,
        (|gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2| * |x| ^ (qp.1 + qp.2)) *
          (σ ^ ((θ - (qp.2 : ℝ)) - 1) *
            (1 + σ) ^ (-((θ - (qp.2 : ℝ)) + (α₁ - a + (qp.2 : ℝ)))))
  have hmaj_int : IntegrableOn maj (Ioi (2 * |x|)) := by
    refine Integrable.add (Integrable.add ?_ ?_) ?_
    · exact ((hp_base_int 0 (Nat.zero_le D)).mono_set (Ioi_subset_Ioi h2x.le)).const_mul _
    · exact (integrableOn_Ioi_rpow_of_lt (by simp only [θ]; linarith) h2x).const_mul _
    · refine integrable_finsetSum _ fun qp hqp => ?_
      have hpD : qp.2 ≤ D := by
        have hm := (Finset.mem_filter.1 hqp).1
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hm).2)
      exact ((hp_base_int qp.2 hpD).mono_set (Ioi_subset_Ioi h2x.le)).const_mul _
  have hpt : ∀ σ ∈ Ioi (2 * |x|),
      ‖σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
          ((1 - x) ^ (α₁ - 1) * (1 + x / σ) ^ (α₂ - 1))
        - σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
          (∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
            (gbinom (α₁ - 1) (j - p) * (-x) ^ (j - p)) *
              (gbinom (α₂ - 1) p * (x / σ) ^ p))‖
        ≤ maj σ := by
    intro σ hσ
    have hσ2 : 2 * |x| < σ := hσ
    have hσ0 : 0 < σ := lt_trans h2x hσ2
    have hdiv : |x / σ| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hσ0, div_le_iff₀ hσ0]
      linarith
    have h1div : 0 < 1 + x / σ := by linarith [(abs_le.1 hdiv).1]
    have hnx : |-x| ≤ 1 / 2 := by rw [abs_neg]; linarith
    rw [← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂))),
      mul_sub_triangle_sum D ((1 - x) ^ (α₁ - 1)) ((1 + x / σ) ^ (α₂ - 1))
        (fun q => gbinom (α₁ - 1) q * (-x) ^ q)
        (fun p => gbinom (α₂ - 1) p * (x / σ) ^ p)]
    have hrem1 : |(1 - x) ^ (α₁ - 1) - ∑ q ∈ Finset.range (D + 1),
        gbinom (α₁ - 1) q * (-x) ^ q| ≤ C₁ * |x| ^ (D + 1) := by
      have h := hC₁ (-x) hnx
      rw [binomRemainder, show (1 : ℝ) + -x = 1 - x from by ring, abs_neg] at h
      exact h
    have hB_le : |(1 + x / σ) ^ (α₂ - 1)| ≤ (3 / 2 : ℝ) ^ (α₂ - 1) := by
      rw [abs_of_nonneg (Real.rpow_nonneg h1div.le _)]
      exact Real.rpow_le_rpow h1div.le (by linarith [(abs_le.1 hdiv).2]) (by linarith)
    have hSA_le : |∑ q ∈ Finset.range (D + 1), gbinom (α₁ - 1) q * (-x) ^ q| ≤ CSA := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul, abs_pow, abs_neg]
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx1) (abs_nonneg _)
    have hrem2 : |(1 + x / σ) ^ (α₂ - 1) - ∑ p ∈ Finset.range (D + 1),
        gbinom (α₂ - 1) p * (x / σ) ^ p|
          ≤ C₂ * |x| ^ (D + 1) * σ ^ (-(((D : ℝ) + 1))) := by
      have h := hC₂ (x / σ) hdiv
      rw [binomRemainder] at h
      refine h.trans_eq ?_
      rw [abs_div, abs_of_pos hσ0, div_pow, div_eq_mul_inv, ← mul_assoc,
        ← Real.rpow_natCast σ (D + 1), ← Real.rpow_neg hσ0.le, Nat.cast_add, Nat.cast_one]
    have htri1 :
        |((1 - x) ^ (α₁ - 1) - ∑ q ∈ Finset.range (D + 1), gbinom (α₁ - 1) q * (-x) ^ q) *
            (1 + x / σ) ^ (α₂ - 1)
          + (∑ q ∈ Finset.range (D + 1), gbinom (α₁ - 1) q * (-x) ^ q) *
            ((1 + x / σ) ^ (α₂ - 1) - ∑ p ∈ Finset.range (D + 1),
              gbinom (α₂ - 1) p * (x / σ) ^ p)
          + ∑ qp ∈ Sfilt,
              (gbinom (α₁ - 1) qp.1 * (-x) ^ qp.1) *
                (gbinom (α₂ - 1) qp.2 * (x / σ) ^ qp.2)|
          ≤ C₁ * (3 / 2 : ℝ) ^ (α₂ - 1) * |x| ^ (D + 1)
            + CSA * C₂ * |x| ^ (D + 1) * σ ^ (-(((D : ℝ) + 1)))
            + ∑ qp ∈ Sfilt,
                |gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2| *
                  |x| ^ (qp.1 + qp.2) * σ ^ (-(qp.2 : ℝ)) := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul]
        calc |(1 - x) ^ (α₁ - 1) - ∑ q ∈ Finset.range (D + 1), gbinom (α₁ - 1) q * (-x) ^ q| *
              |(1 + x / σ) ^ (α₂ - 1)|
            ≤ (C₁ * |x| ^ (D + 1)) * (3 / 2 : ℝ) ^ (α₂ - 1) :=
              mul_le_mul hrem1 hB_le (abs_nonneg _) (by positivity)
          _ = C₁ * (3 / 2 : ℝ) ^ (α₂ - 1) * |x| ^ (D + 1) := by ring
      · rw [abs_mul]
        calc |∑ q ∈ Finset.range (D + 1), gbinom (α₁ - 1) q * (-x) ^ q| *
              |(1 + x / σ) ^ (α₂ - 1) - ∑ p ∈ Finset.range (D + 1),
                gbinom (α₂ - 1) p * (x / σ) ^ p|
            ≤ CSA * (C₂ * |x| ^ (D + 1) * σ ^ (-(((D : ℝ) + 1)))) :=
              mul_le_mul hSA_le hrem2 (abs_nonneg _) hCSA0
          _ = CSA * C₂ * |x| ^ (D + 1) * σ ^ (-(((D : ℝ) + 1))) := by ring
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun qp _ => ?_)
        have hab : |(-x) ^ qp.1 * (x / σ) ^ qp.2|
            = |x| ^ (qp.1 + qp.2) * σ ^ (-(qp.2 : ℝ)) := by
          rw [abs_mul, abs_pow, abs_neg, abs_pow, abs_div, abs_of_pos hσ0,
            div_pow, div_eq_mul_inv, ← mul_assoc, ← pow_add,
            ← Real.rpow_natCast σ qp.2, ← Real.rpow_neg hσ0.le]
        rw [show (gbinom (α₁ - 1) qp.1 * (-x) ^ qp.1) *
              (gbinom (α₂ - 1) qp.2 * (x / σ) ^ qp.2)
            = (gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2) *
                ((-x) ^ qp.1 * (x / σ) ^ qp.2) from by ring,
          abs_mul (gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2), hab, ← mul_assoc]
    have hw : (0 : ℝ) ≤ σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) := by positivity
    refine (mul_le_mul_of_nonneg_left htri1 hw).trans ?_
    rw [mul_add, mul_add, Finset.mul_sum]
    simp only [maj]
    refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun qp _ => ?_)
    · rw [Nat.cast_zero, sub_zero, add_zero,
        show θ - 1 = a + α₂ - 2 from by simp only [θ]; ring,
        show -(θ + (α₁ - a)) = 1 - (α₁ + α₂) from by simp only [θ]; ring]
      exact le_of_eq (by ring)
    · have hw1 : (1 + σ) ^ (1 - (α₁ + α₂)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hpow : σ ^ (a + α₂ - 2) * σ ^ (-(((D : ℝ) + 1))) = σ ^ (θ - 2 - (D : ℝ)) := by
        rw [← Real.rpow_add hσ0]
        congr 1
        simp only [θ]
        ring
      calc σ ^ (a + α₂ - 2) * (1 + σ) ^ (1 - (α₁ + α₂)) *
            (CSA * C₂ * |x| ^ (D + 1) * σ ^ (-(((D : ℝ) + 1))))
          = (CSA * C₂ * |x| ^ (D + 1)) * (σ ^ (a + α₂ - 2) * σ ^ (-(((D : ℝ) + 1)))) *
              (1 + σ) ^ (1 - (α₁ + α₂)) := by ring
        _ = (CSA * C₂ * |x| ^ (D + 1)) * σ ^ (θ - 2 - (D : ℝ)) *
              (1 + σ) ^ (1 - (α₁ + α₂)) := by rw [hpow]
        _ ≤ (CSA * C₂ * |x| ^ (D + 1)) * σ ^ (θ - 2 - (D : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hw1 (by positivity)
        _ = (CSA * C₂ * |x| ^ (D + 1)) * σ ^ (θ - 2 - (D : ℝ)) := mul_one _
    · have hpow : σ ^ (a + α₂ - 2) * σ ^ (-(qp.2 : ℝ)) = σ ^ ((θ - (qp.2 : ℝ)) - 1) := by
        rw [← Real.rpow_add hσ0]
        congr 1
        simp only [θ]
        ring
      rw [show -((θ - (qp.2 : ℝ)) + (α₁ - a + (qp.2 : ℝ))) = 1 - (α₁ + α₂)
        from by simp only [θ]; ring, ← hpow]
      exact le_of_eq (by ring)
  refine (norm_integral_le_of_norm_le hmaj_int
    ((ae_restrict_mem measurableSet_Ioi).mono hpt)).trans ?_
  -- integrate each of the 3 pieces of `maj`
  have hi1 : IntegrableOn
      (fun σ : ℝ => (C₁ * (3 / 2 : ℝ) ^ (α₂ - 1) * |x| ^ (D + 1)) *
        (σ ^ ((θ - ((0 : ℕ) : ℝ)) - 1) *
          (1 + σ) ^ (-((θ - ((0 : ℕ) : ℝ)) + (α₁ - a + ((0 : ℕ) : ℝ))))))
      (Ioi (2 * |x|)) :=
    ((hp_base_int 0 (Nat.zero_le D)).mono_set (Ioi_subset_Ioi h2x.le)).const_mul _
  have hi2 : IntegrableOn
      (fun σ : ℝ => (CSA * C₂ * |x| ^ (D + 1)) * σ ^ (θ - 2 - (D : ℝ)))
      (Ioi (2 * |x|)) :=
    (integrableOn_Ioi_rpow_of_lt (by simp only [θ]; linarith) h2x).const_mul _
  have hi3 : IntegrableOn
      (fun σ : ℝ => ∑ qp ∈ Sfilt,
        (|gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2| * |x| ^ (qp.1 + qp.2)) *
          (σ ^ ((θ - (qp.2 : ℝ)) - 1) *
            (1 + σ) ^ (-((θ - (qp.2 : ℝ)) + (α₁ - a + (qp.2 : ℝ))))))
      (Ioi (2 * |x|)) := by
    refine integrable_finsetSum _ fun qp hqp => ?_
    have hpD : qp.2 ≤ D := by
      have hm := (Finset.mem_filter.1 hqp).1
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hm).2)
    exact ((hp_base_int qp.2 hpD).mono_set (Ioi_subset_Ioi h2x.le)).const_mul _
  have hi12 : IntegrableOn
      (fun σ : ℝ =>
        (C₁ * (3 / 2 : ℝ) ^ (α₂ - 1) * |x| ^ (D + 1)) *
          (σ ^ ((θ - ((0 : ℕ) : ℝ)) - 1) *
            (1 + σ) ^ (-((θ - ((0 : ℕ) : ℝ)) + (α₁ - a + ((0 : ℕ) : ℝ)))))
        + (CSA * C₂ * |x| ^ (D + 1)) * σ ^ (θ - 2 - (D : ℝ)))
      (Ioi (2 * |x|)) := hi1.add hi2
  simp only [maj]
  rw [integral_add hi12 hi3, integral_add hi1 hi2]
  have hp_int_le : ∀ p : ℕ, p ≤ D →
      ∫ σ in Ioi (2 * |x|),
        σ ^ ((θ - (p : ℝ)) - 1) * (1 + σ) ^ (-((θ - (p : ℝ)) + (α₁ - a + (p : ℝ))))
          ≤ eulerBeta (θ - (p : ℝ)) (α₁ - a + (p : ℝ)) := by
    intro p hpD
    have hmono := setIntegral_mono_subset measurableSet_Ioi measurableSet_Ioi
      (Ioi_subset_Ioi h2x.le)
      ((hp_base_int p hpD).mono_set (Ioi_subset_Ioi h2x.le)).aestronglyMeasurable
      (hp_base_int p hpD)
      (fun σ hσ => ⟨by have hσ0 : 0 < σ := lt_trans h2x hσ; positivity, le_rfl⟩)
      (fun σ hσ => by have hσ0 : 0 < σ := hσ; positivity)
    refine hmono.trans_eq ?_
    rw [integral_Ioi_rpow_mul_add_rpow (θ - (p : ℝ)) (α₁ - a + (p : ℝ)) one_pos,
      Real.one_rpow, mul_one]
  have hb1 : ∫ σ in Ioi (2 * |x|),
      (C₁ * (3 / 2 : ℝ) ^ (α₂ - 1) * |x| ^ (D + 1)) *
        (σ ^ ((θ - ((0 : ℕ) : ℝ)) - 1) *
          (1 + σ) ^ (-((θ - ((0 : ℕ) : ℝ)) + (α₁ - a + ((0 : ℕ) : ℝ)))))
        ≤ K₁ * |x| ^ θ := by
    rw [integral_const_mul]
    have h0le := hp_int_le 0 (Nat.zero_le D)
    rw [Nat.cast_zero, sub_zero, add_zero] at h0le ⊢
    have hxD : |x| ^ (D + 1) ≤ |x| ^ θ := by
      rw [← Real.rpow_natCast |x| (D + 1), Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 haD1.le
    calc (C₁ * (3 / 2 : ℝ) ^ (α₂ - 1) * |x| ^ (D + 1)) *
          ∫ σ in Ioi (2 * |x|), σ ^ (θ - 1) * (1 + σ) ^ (-(θ + (α₁ - a)))
        ≤ (C₁ * (3 / 2 : ℝ) ^ (α₂ - 1) * |x| ^ θ) * eulerBeta θ (α₁ - a) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxD (by positivity)) h0le
            (setIntegral_nonneg measurableSet_Ioi fun σ hσ => by
              have hσ0 : 0 < σ := lt_trans h2x hσ; positivity)
            (by positivity)
      _ = K₁ * |x| ^ θ := by simp only [K₁]; ring
  have hb2 : ∫ σ in Ioi (2 * |x|),
      (CSA * C₂ * |x| ^ (D + 1)) * σ ^ (θ - 2 - (D : ℝ))
        ≤ K₂ * |x| ^ θ := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by simp only [θ]; linarith) h2x,
      show θ - 2 - (D : ℝ) + 1 = -(((D : ℝ) + 1) - θ) from by ring, neg_div_neg_eq,
      Real.mul_rpow (by norm_num) hx0.le, ← Real.rpow_natCast |x| (D + 1),
      Nat.cast_add, Nat.cast_one]
    have hxpow : |x| ^ ((D : ℝ) + 1) * |x| ^ (-(((D : ℝ) + 1) - θ)) = |x| ^ θ := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    refine le_of_eq ?_
    calc CSA * C₂ * |x| ^ ((D : ℝ) + 1) *
          (2 ^ (-(((D : ℝ) + 1) - θ)) * |x| ^ (-(((D : ℝ) + 1) - θ)) /
            (((D : ℝ) + 1) - θ))
        = (CSA * C₂ * 2 ^ (θ - ((D : ℝ) + 1)) / ((D : ℝ) + 1 - θ)) *
            (|x| ^ ((D : ℝ) + 1) * |x| ^ (-(((D : ℝ) + 1) - θ))) := by
            rw [show -(((D : ℝ) + 1) - θ) = θ - ((D : ℝ) + 1) from by ring]
            ring
      _ = K₂ * |x| ^ θ := by rw [hxpow]
  have hb3 : ∫ σ in Ioi (2 * |x|),
      (∑ qp ∈ Sfilt,
        (|gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2| * |x| ^ (qp.1 + qp.2)) *
          (σ ^ ((θ - (qp.2 : ℝ)) - 1) *
            (1 + σ) ^ (-((θ - (qp.2 : ℝ)) + (α₁ - a + (qp.2 : ℝ))))))
        ≤ K₃ * |x| ^ θ := by
    rw [integral_finsetSum]
    · simp only [K₃, Finset.sum_mul]
      refine Finset.sum_le_sum fun qp hqp => ?_
      rw [integral_const_mul]
      have hm := Finset.mem_filter.1 hqp
      have hpD : qp.2 ≤ D :=
        Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hm.1).2)
      have hqp_gt : (D : ℝ) + 1 ≤ ((qp.1 + qp.2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hm.2
      have hxp : |x| ^ (qp.1 + qp.2) ≤ |x| ^ θ := by
        rw [← Real.rpow_natCast |x| (qp.1 + qp.2)]
        exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (le_trans haD1.le hqp_gt)
      calc (|gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2| * |x| ^ (qp.1 + qp.2)) *
            ∫ σ in Ioi (2 * |x|),
              σ ^ ((θ - (qp.2 : ℝ)) - 1) *
                (1 + σ) ^ (-((θ - (qp.2 : ℝ)) + (α₁ - a + (qp.2 : ℝ))))
          ≤ (|gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2| * |x| ^ θ) *
              eulerBeta (θ - (qp.2 : ℝ)) (α₁ - a + (qp.2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxp (abs_nonneg _)) (hp_int_le qp.2 hpD)
              (setIntegral_nonneg measurableSet_Ioi fun σ hσ => by
                have hσ0 : 0 < σ := lt_trans h2x hσ; positivity)
              (by positivity)
        _ = |gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2| *
              eulerBeta (θ - (qp.2 : ℝ)) (α₁ - a + (qp.2 : ℝ)) * |x| ^ θ := by ring
    · intro qp hqp
      have hpD : qp.2 ≤ D :=
        Nat.lt_succ_iff.1 (Finset.mem_range.1
          (Finset.mem_product.1 (Finset.mem_filter.1 hqp).1).2)
      exact ((hp_base_int qp.2 hpD).mono_set (Ioi_subset_Ioi h2x.le)).const_mul _
  calc (∫ σ in Ioi (2 * |x|),
          (C₁ * (3 / 2 : ℝ) ^ (α₂ - 1) * |x| ^ (D + 1)) *
            (σ ^ ((θ - ((0 : ℕ) : ℝ)) - 1) *
              (1 + σ) ^ (-((θ - ((0 : ℕ) : ℝ)) + (α₁ - a + ((0 : ℕ) : ℝ))))))
        + (∫ σ in Ioi (2 * |x|),
            (CSA * C₂ * |x| ^ (D + 1)) * σ ^ (θ - 2 - (D : ℝ)))
        + ∫ σ in Ioi (2 * |x|),
            ∑ qp ∈ Sfilt,
              (|gbinom (α₁ - 1) qp.1 * gbinom (α₂ - 1) qp.2| * |x| ^ (qp.1 + qp.2)) *
                (σ ^ ((θ - (qp.2 : ℝ)) - 1) *
                  (1 + σ) ^ (-((θ - (qp.2 : ℝ)) + (α₁ - a + (qp.2 : ℝ)))))
      ≤ K₁ * |x| ^ θ + K₂ * |x| ^ θ + K₃ * |x| ^ θ :=
        add_le_add (add_le_add hb1 hb2) hb3
    _ = (K₁ + K₂ + K₃) * |x| ^ θ := by ring

/-- **Small-argument tail bound for `G_a`.**  When `1 < α₁`, `1 < α₂`, `0 < a < α₁`, and
`D < a + α₂ - 1 < D + 1`, there is `C ≥ 0` such that `|G_a(x)| ≤ C |x|^{a+α₂-1}` for all
`|x| ≤ 1`. -/
theorem exists_abs_cornerDatum_small {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (ha0 : 0 < a) (haα : a < α₁) {D : ℕ} (hDa : (D : ℝ) < a + α₂ - 1)
    (haD1 : a + α₂ - 1 < (D : ℝ) + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 →
      |cornerDatum α₁ α₂ a D x| ≤ C * |x| ^ (a + α₂ - 1) := by
  have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos (by linarith) (by linarith)
  have hθ0 : 0 < a + α₂ - 1 := lt_of_le_of_lt (Nat.cast_nonneg D) hDa
  obtain ⟨CF, hCF0, hCF⟩ := exists_abs_kFar_sub_pFar_le h₁ h₂ ha0 haα hDa haD1
  set CNK : ℝ := 2 ^ (α₁ - 1) * 3 ^ (α₂ - 1) * 2 ^ a / a
  set CNP : ℝ := ∑ j ∈ Finset.range (D + 1), ∑ p ∈ Finset.range (j + 1),
    |gbinom (α₂ - 1) p * gbinom (α₁ - 1) (j - p)| *
      2 ^ (a + α₂ - 1 - (p : ℝ)) / (a + α₂ - 1 - (p : ℝ))
  have hCNK0 : 0 ≤ CNK := by positivity
  have hCNP0 : 0 ≤ CNP := Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun p hp => by
    have hjD : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hpj : p ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    have hpD : (p : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans hpj hjD
    have hden : 0 < a + α₂ - 1 - (p : ℝ) := by linarith
    positivity
  set Csmall : ℝ := (eulerBeta α₁ α₂)⁻¹ * (CNK + CNP + CF)
  have hCsmall0 : 0 ≤ Csmall := by positivity
  -- compact bound on `[-1, 1]` for `1/4 ≤ |x| ≤ 1`
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_cornerDatum h₁ h₂ ha0 haα D).continuousOn
  set Cmid : ℝ := max 0 M / (1 / 4 : ℝ) ^ (a + α₂ - 1)
  have hCmid0 : 0 ≤ Cmid := div_nonneg (le_max_left 0 M) (by positivity)
  refine ⟨Csmall + Cmid, add_nonneg hCsmall0 hCmid0, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [cornerDatum_zero (by linarith) (by linarith) haα hθ0 D, abs_zero,
      Real.zero_rpow hθ0.ne', mul_zero]
  · have habs_pos : 0 < |x| := abs_pos.2 hx0
    rcases le_or_gt |x| (1 / 4 : ℝ) with hquarter | hquarter
    · have hBG : eulerBeta α₁ α₂ * cornerDatum α₁ α₂ a D x
          = kNear α₁ α₂ a x - pNear α₁ α₂ a D x + (kFar α₁ α₂ a x - pFar α₁ α₂ a D x) := by
        rw [cornerDatum, mul_sub, mul_oneAtomKernel_split h₁ h₂ ha0 haα habs_pos hquarter,
          mul_cornerPoly_split h₁ h₂ haα hDa habs_pos]
        ring
      have hBG_abs : |eulerBeta α₁ α₂ * cornerDatum α₁ α₂ a D x|
          ≤ (CNK + CNP + CF) * |x| ^ (a + α₂ - 1) := by
        rw [hBG]
        calc |kNear α₁ α₂ a x - pNear α₁ α₂ a D x + (kFar α₁ α₂ a x - pFar α₁ α₂ a D x)|
            ≤ |kNear α₁ α₂ a x - pNear α₁ α₂ a D x| + |kFar α₁ α₂ a x - pFar α₁ α₂ a D x| :=
              abs_add_le _ _
          _ ≤ (|kNear α₁ α₂ a x| + |pNear α₁ α₂ a D x|)
                + |kFar α₁ α₂ a x - pFar α₁ α₂ a D x| :=
              add_le_add (abs_sub _ _) le_rfl
          _ ≤ (CNK * |x| ^ (a + α₂ - 1) + CNP * |x| ^ (a + α₂ - 1))
                + CF * |x| ^ (a + α₂ - 1) :=
              add_le_add (add_le_add (abs_kNear_le h₁ h₂ ha0 habs_pos hquarter)
                (abs_pNear_le h₁ h₂ hDa habs_pos hquarter))
                (hCF x habs_pos hquarter)
          _ = (CNK + CNP + CF) * |x| ^ (a + α₂ - 1) := by ring
      rw [abs_mul, abs_of_pos hB] at hBG_abs
      have h1 : |cornerDatum α₁ α₂ a D x| ≤ Csmall * |x| ^ (a + α₂ - 1) := by
        have := mul_le_mul_of_nonneg_left hBG_abs (inv_nonneg.2 hB.le)
        rwa [inv_mul_cancel_left₀ hB.ne', ← mul_assoc] at this
      exact h1.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hCmid0) (Real.rpow_nonneg habs_pos.le _))
    · have hxmem : x ∈ Icc (-1 : ℝ) 1 := abs_le.1 hx
      have hMx : |cornerDatum α₁ α₂ a D x| ≤ max 0 M := by
        have h := hM x hxmem
        rw [Real.norm_eq_abs] at h
        exact le_trans h (le_max_right 0 M)
      have hqpow : (1 / 4 : ℝ) ^ (a + α₂ - 1) ≤ |x| ^ (a + α₂ - 1) :=
        Real.rpow_le_rpow (by norm_num) hquarter.le hθ0.le
      have h2 : |cornerDatum α₁ α₂ a D x| ≤ Cmid * |x| ^ (a + α₂ - 1) := by
        calc |cornerDatum α₁ α₂ a D x| ≤ max 0 M := hMx
          _ = Cmid * (1 / 4 : ℝ) ^ (a + α₂ - 1) := by
                simp only [Cmid]
                rw [div_mul_cancel₀ _ (by positivity)]
          _ ≤ Cmid * |x| ^ (a + α₂ - 1) :=
                mul_le_mul_of_nonneg_left hqpow hCmid0
      exact h2.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hCsmall0) (Real.rpow_nonneg habs_pos.le _))

end TailBoundsAndRegularity

/-! ## Transform identity and unconditional existence of the corner witness -/

section TransformIdentityAndCornerWitness

private lemma lacunarySum_homogeneous_zpow {l₀ κ : ℝ} (hl₀ : 1 < l₀) (G : ℝ → ℝ)
    (m : ℤ) (τ : ℝ) :
    lacunarySum l₀ κ G (l₀ ^ (m : ℝ) * τ) = l₀ ^ ((m : ℝ) * (κ - 1)) * lacunarySum l₀ κ G τ := by
  have hl₀0 : (0 : ℝ) < l₀ := by linarith
  have hterm : ∀ k : ℤ, l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * (l₀ ^ (m : ℝ) * τ))
      = l₀ ^ ((m : ℝ) * (κ - 1)) * (l₀ ^ ((((k - m : ℤ)) : ℝ) * (κ - 1)) *
          G (l₀ ^ (-(((k - m : ℤ)) : ℝ)) * τ)) := by
    intro k
    have hcast : (((k - m : ℤ)) : ℝ) = (k : ℝ) - (m : ℝ) := by push_cast; ring
    rw [hcast]
    have e1 : l₀ ^ (-((k : ℝ) - (m : ℝ))) * τ = l₀ ^ (-(k : ℝ)) * (l₀ ^ (m : ℝ) * τ) := by
      rw [show -((k : ℝ) - (m : ℝ)) = -(k : ℝ) + (m : ℝ) from by ring, Real.rpow_add hl₀0]
      ring
    have e2 : l₀ ^ ((m : ℝ) * (κ - 1)) * l₀ ^ (((k : ℝ) - (m : ℝ)) * (κ - 1))
        = l₀ ^ ((k : ℝ) * (κ - 1)) := by
      rw [← Real.rpow_add hl₀0]
      congr 1
      ring
    rw [e1, ← e2]
    ring
  have hshift : ∑' k : ℤ, l₀ ^ ((((k - m : ℤ)) : ℝ) * (κ - 1)) *
      G (l₀ ^ (-(((k - m : ℤ)) : ℝ)) * τ)
      = ∑' j : ℤ, l₀ ^ ((j : ℝ) * (κ - 1)) * G (l₀ ^ (-(j : ℝ)) * τ) := by
    have hfun : (fun k : ℤ => l₀ ^ ((((k - m : ℤ)) : ℝ) * (κ - 1)) *
        G (l₀ ^ (-(((k - m : ℤ)) : ℝ)) * τ))
        = fun k : ℤ => (fun j : ℤ => l₀ ^ ((j : ℝ) * (κ - 1)) * G (l₀ ^ (-(j : ℝ)) * τ))
            ((Equiv.subRight m) k) := by
      funext k
      simp only [Equiv.subRight_apply]
    rw [hfun]
    exact (Equiv.subRight m).tsum_eq
      (fun j : ℤ => l₀ ^ ((j : ℝ) * (κ - 1)) * G (l₀ ^ (-(j : ℝ)) * τ))
  rw [lacunarySum, lacunarySum, tsum_congr hterm, tsum_mul_left, hshift]

private lemma summable_lacunary_everywhere {l₀ κ θ dg C : ℝ} (hl₀ : 1 < l₀) {G : ℝ → ℝ}
    (hG0 : G 0 = 0)
    (hsmall : ∀ x : ℝ, |x| ≤ 1 → |G x| ≤ C * |x| ^ θ)
    (hlarge : ∀ x : ℝ, 1 ≤ |x| → |G x| ≤ C * |x| ^ dg)
    (hdg : dg < κ - 1) (hθ : κ - 1 < θ) (τ : ℝ) :
    Summable fun k : ℤ => l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * τ) := by
  by_cases hτ : τ = 0
  · subst hτ
    have hzero : (fun k : ℤ => l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * 0))
        = fun _ : ℤ => (0 : ℝ) := by
      funext k
      rw [mul_zero, hG0, mul_zero]
    rw [hzero]
    exact summable_zero
  · exact summable_lacunary hl₀ hsmall hlarge hdg hθ hτ

private lemma exists_lacunarySum_abs_le_homogeneous {l₀ κ θ dg C : ℝ} (hl₀ : 1 < l₀)
    (hC0 : 0 ≤ C) {G : ℝ → ℝ} (hG0 : G 0 = 0)
    (hsmall : ∀ x : ℝ, |x| ≤ 1 → |G x| ≤ C * |x| ^ θ)
    (hlarge : ∀ x : ℝ, 1 ≤ |x| → |G x| ≤ C * |x| ^ dg)
    (hdg0 : 0 ≤ dg) (hdg : dg < κ - 1) (hθ : κ - 1 < θ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      (∀ τ : ℝ, lacunarySum l₀ κ (fun x => |G x|) τ ≤ M₀ * |τ| ^ (κ - 1)) ∧
      (∀ τ : ℝ, |lacunarySum l₀ κ G τ| ≤ M₀ * |τ| ^ (κ - 1)) := by
  have hl₀0 : (0 : ℝ) < l₀ := by linarith
  have hκ1 : 0 < κ - 1 := lt_of_le_of_lt hdg0 hdg
  have hθ0 : 0 < θ := lt_trans hκ1 hθ
  set r₁ : ℝ := l₀ ^ (κ - 1 - θ)
  set r₂ : ℝ := l₀ ^ (dg - (κ - 1))
  have hr₁0 : 0 ≤ r₁ := Real.rpow_nonneg hl₀0.le _
  have hr₁1 : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
  have hr₂0 : 0 ≤ r₂ := Real.rpow_nonneg hl₀0.le _
  have hr₂1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
  set M₀ : ℝ := C * l₀ ^ θ * (r₁ / (1 - r₁)) + C * l₀ ^ dg + C * l₀ ^ dg * (r₂ / (1 - r₂))
  have hM₀0 : 0 ≤ M₀ := by
    have : 0 < 1 - r₁ := by linarith
    have : 0 < 1 - r₂ := by linarith
    positivity
  have hsmall_abs : ∀ x : ℝ, |x| ≤ 1 → |(|G x|)| ≤ C * |x| ^ θ := by
    intro x hx; rw [abs_abs]; exact hsmall x hx
  have hlarge_abs : ∀ x : ℝ, 1 ≤ |x| → |(|G x|)| ≤ C * |x| ^ dg := by
    intro x hx; rw [abs_abs]; exact hlarge x hx
  have hann : ∀ u : ℝ, 1 ≤ |u| → |u| ≤ l₀ →
      lacunarySum l₀ κ (fun x => |G x|) u ≤ M₀ := by
    intro u hu1 hul₀
    have hu_ne : u ≠ 0 := abs_pos.1 (lt_of_lt_of_le one_pos hu1)
    set h : ℤ → ℝ := fun k => l₀ ^ ((k : ℝ) * (κ - 1)) * |G (l₀ ^ (-(k : ℝ)) * u)|
    have hsum : Summable h :=
      summable_lacunary hl₀ hsmall_abs hlarge_abs hdg hθ hu_ne
    have hpos_bd : ∀ n : ℕ, h ((n : ℤ) + 1) ≤ (C * l₀ ^ θ * r₁) * r₁ ^ n := by
      intro n
      have hcast : (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hle1 : l₀ ^ (-(((n : ℤ) + 1 : ℤ) : ℝ)) * |u| ≤ 1 := by
        rw [hcast, rpow_neg_mul_le_one_iff hl₀0]
        refine le_trans hul₀ ?_
        nth_rewrite 1 [show l₀ = l₀ ^ (1 : ℝ) from (Real.rpow_one l₀).symm]
        exact Real.rpow_le_rpow_of_exponent_le hl₀.le
          (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
      have hb := abs_lacunary_term_small (κ := κ) hl₀ hsmall hle1
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl₀0 _)] at hb
      refine hb.trans ?_
      have huθ : |u| ^ θ ≤ l₀ ^ θ := Real.rpow_le_rpow (by positivity) hul₀ hθ0.le
      have hrpow : l₀ ^ ((((n : ℤ) + 1 : ℤ) : ℝ) * (κ - 1 - θ)) = r₁ * r₁ ^ n := by
        rw [hcast, show ((n : ℝ) + 1) * (κ - 1 - θ) = (κ - 1 - θ) + (κ - 1 - θ) * (n : ℝ)
          from by ring, Real.rpow_add hl₀0, Real.rpow_mul hl₀0.le, Real.rpow_natCast]
      rw [hrpow]
      calc C * |u| ^ θ * (r₁ * r₁ ^ n) ≤ C * l₀ ^ θ * (r₁ * r₁ ^ n) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huθ hC0) (by positivity)
        _ = (C * l₀ ^ θ * r₁) * r₁ ^ n := by ring
    have hneg_bd : ∀ n : ℕ, h (-((n : ℤ) + 1)) ≤ (C * l₀ ^ dg * r₂) * r₂ ^ n := by
      intro n
      have hcast : ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n : ℝ) + 1) := by push_cast; ring
      have hge1 : 1 ≤ l₀ ^ (-((-((n : ℤ) + 1) : ℤ) : ℝ)) * |u| := by
        rw [hcast, neg_neg]
        have h1 : (1 : ℝ) ≤ l₀ ^ ((n : ℝ) + 1) :=
          Real.one_le_rpow hl₀.le (by positivity)
        nlinarith
      have hb := abs_lacunary_term_large (κ := κ) hl₀ hlarge hge1
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl₀0 _)] at hb
      refine hb.trans ?_
      have hudg : |u| ^ dg ≤ l₀ ^ dg := Real.rpow_le_rpow (by positivity) hul₀ hdg0
      have hrpow : l₀ ^ (((-((n : ℤ) + 1) : ℤ) : ℝ) * (κ - 1 - dg)) = r₂ * r₂ ^ n := by
        rw [hcast,
          show -((n : ℝ) + 1) * (κ - 1 - dg) = (dg - (κ - 1)) + (dg - (κ - 1)) * (n : ℝ)
            from by ring,
          Real.rpow_add hl₀0, Real.rpow_mul hl₀0.le, Real.rpow_natCast]
      rw [hrpow]
      calc C * |u| ^ dg * (r₂ * r₂ ^ n) ≤ C * l₀ ^ dg * (r₂ * r₂ ^ n) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hudg hC0) (by positivity)
        _ = (C * l₀ ^ dg * r₂) * r₂ ^ n := by ring
    have h0_bd : h 0 ≤ C * l₀ ^ dg := by
      simp only [h, Int.cast_zero, zero_mul, Real.rpow_zero, one_mul, neg_zero]
      exact (hlarge u hu1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hul₀ hdg0) hC0)
    have hsum_pos : Summable (fun n : ℕ => h ((n : ℤ) + 1)) :=
      hsum.comp_injective fun _ _ h' => by omega
    have hsum_neg : Summable (fun n : ℕ => h (-((n : ℤ) + 1))) :=
      hsum.comp_injective fun _ _ h' => by omega
    have hgeom1 : Summable (fun n : ℕ => (C * l₀ ^ θ * r₁) * r₁ ^ n) :=
      (summable_geometric_of_lt_one hr₁0 hr₁1).mul_left _
    have hgeom2 : Summable (fun n : ℕ => (C * l₀ ^ dg * r₂) * r₂ ^ n) :=
      (summable_geometric_of_lt_one hr₂0 hr₂1).mul_left _
    change ∑' k : ℤ, h k ≤ M₀
    rw [tsum_of_add_one_of_neg_add_one hsum_pos hsum_neg]
    have ht1 : ∑' n : ℕ, h ((n : ℤ) + 1) ≤ C * l₀ ^ θ * (r₁ / (1 - r₁)) := by
      refine (hsum_pos.tsum_le_tsum hpos_bd hgeom1).trans_eq ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr₁0 hr₁1]
      ring
    have ht2 : ∑' n : ℕ, h (-((n : ℤ) + 1)) ≤ C * l₀ ^ dg * (r₂ / (1 - r₂)) := by
      refine (hsum_neg.tsum_le_tsum hneg_bd hgeom2).trans_eq ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr₂0 hr₂1]
      ring
    linarith
  have hmain : ∀ τ : ℝ, lacunarySum l₀ κ (fun x => |G x|) τ ≤ M₀ * |τ| ^ (κ - 1) := by
    intro τ
    by_cases hτ : τ = 0
    · subst hτ
      have h0 : lacunarySum l₀ κ (fun x => |G x|) 0 = 0 := by
        unfold lacunarySum
        convert tsum_zero with k
        simp [hG0]
      rw [h0, abs_zero, Real.zero_rpow hκ1.ne', mul_zero]
    · have hT : 0 < |τ| := abs_pos.2 hτ
      have hlog : 0 < Real.log l₀ := Real.log_pos hl₀
      set m : ℤ := ⌊Real.log |τ| / Real.log l₀⌋
      set u : ℝ := l₀ ^ (-(m : ℝ)) * τ
      have hm_le : (m : ℝ) * Real.log l₀ ≤ Real.log |τ| :=
        (le_div_iff₀ hlog).1 (Int.floor_le _)
      have hm_lt : Real.log |τ| < ((m : ℝ) + 1) * Real.log l₀ :=
        (div_lt_iff₀ hlog).1 (Int.lt_floor_add_one _)
      have hl₀m_le : l₀ ^ (m : ℝ) ≤ |τ| := by
        rw [Real.rpow_def_of_pos hl₀0, ← Real.exp_log hT, mul_comm (Real.log l₀)]
        exact Real.exp_le_exp.2 hm_le
      have hl₀m_lt : |τ| ≤ l₀ ^ (m : ℝ) * l₀ := by
        have hlt : |τ| < l₀ ^ ((m : ℝ) + 1) := by
          rw [Real.rpow_def_of_pos hl₀0, ← Real.exp_log hT, mul_comm (Real.log l₀)]
          exact Real.exp_lt_exp.2 hm_lt
        rw [Real.rpow_add hl₀0, Real.rpow_one] at hlt
        exact hlt.le
      have hu_abs : |u| = l₀ ^ (-(m : ℝ)) * |τ| := by
        simp only [u, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl₀0 _)]
      have hu1 : 1 ≤ |u| := by
        rw [hu_abs, one_le_rpow_neg_mul_iff hl₀0]
        exact hl₀m_le
      have hul₀ : |u| ≤ l₀ := by
        rw [hu_abs, Real.rpow_neg hl₀0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hl₀0 _)]
        exact hl₀m_lt
      have hτ_eq : τ = l₀ ^ (m : ℝ) * u := by
        simp only [u, ← mul_assoc, ← Real.rpow_add hl₀0, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hτ_eq, lacunarySum_homogeneous_zpow hl₀ (fun x => |G x|) m u, ← hτ_eq]
      have hpow_le : l₀ ^ ((m : ℝ) * (κ - 1)) ≤ |τ| ^ (κ - 1) := by
        rw [Real.rpow_mul hl₀0.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hl₀0.le _) hl₀m_le hκ1.le
      calc l₀ ^ ((m : ℝ) * (κ - 1)) * lacunarySum l₀ κ (fun x => |G x|) u
          ≤ l₀ ^ ((m : ℝ) * (κ - 1)) * M₀ :=
            mul_le_mul_of_nonneg_left (hann u hu1 hul₀) (Real.rpow_nonneg hl₀0.le _)
        _ ≤ |τ| ^ (κ - 1) * M₀ := mul_le_mul_of_nonneg_right hpow_le hM₀0
        _ = M₀ * |τ| ^ (κ - 1) := mul_comm _ _
  refine ⟨M₀, hM₀0, hmain, fun τ => ?_⟩
  have hsum_abs : Summable (fun k : ℤ =>
      ‖l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * τ)‖) := by
    have hs := summable_lacunary_everywhere hl₀ (G := fun x => |G x|)
      (by rw [hG0, abs_zero]) hsmall_abs hlarge_abs hdg hθ τ
    refine hs.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl₀0 _)]
  refine (norm_tsum_le_tsum_norm hsum_abs).trans ?_
  have heq : (∑' k : ℤ, ‖l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * τ)‖)
      = lacunarySum l₀ κ (fun x => |G x|) τ := by
    unfold lacunarySum
    refine tsum_congr fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl₀0 _)]
  rw [heq]
  exact hmain τ

private lemma continuous_lacunarySum {l₀ κ θ dg C : ℝ} (hl₀ : 1 < l₀)
    (hC0 : 0 ≤ C) {G : ℝ → ℝ} (hG_cont : Continuous G) (hG0 : G 0 = 0)
    (hsmall : ∀ x : ℝ, |x| ≤ 1 → |G x| ≤ C * |x| ^ θ)
    (hlarge : ∀ x : ℝ, 1 ≤ |x| → |G x| ≤ C * |x| ^ dg)
    (hdg0 : 0 ≤ dg) (hdg : dg < κ - 1) (hθ : κ - 1 < θ) :
    Continuous (lacunarySum l₀ κ G) := by
  have hl₀0 : (0 : ℝ) < l₀ := by linarith
  have hκ1 : 0 < κ - 1 := lt_of_le_of_lt hdg0 hdg
  have hθ0 : 0 < θ := lt_trans hκ1 hθ
  obtain ⟨M₀, hM₀0, _, hbd_hom⟩ :=
    exists_lacunarySum_abs_le_homogeneous hl₀ hC0 hG0 hsmall hlarge hdg0 hdg hθ
  -- First, Weierstrass M-test on the wide annulus `S₀ = {τ | l₀⁻¹ ≤ |τ| ≤ l₀^2}`
  set S₀ : Set ℝ := {τ : ℝ | l₀⁻¹ ≤ |τ| ∧ |τ| ≤ l₀ ^ 2}
  set r₁ : ℝ := l₀ ^ (κ - 1 - θ)
  set r₂ : ℝ := l₀ ^ (dg - (κ - 1))
  have hr₁0 : 0 ≤ r₁ := Real.rpow_nonneg hl₀0.le _
  have hr₁1 : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
  have hr₂0 : 0 ≤ r₂ := Real.rpow_nonneg hl₀0.le _
  have hr₂1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
  set Bmid : ℝ := C * (1 + (l₀ ^ 2) ^ dg) * (1 + l₀ ^ (κ - 1))
  set u : ℤ → ℝ := fun k =>
    if 2 ≤ k then C * (l₀ ^ 2) ^ θ * l₀ ^ ((k : ℝ) * (κ - 1 - θ))
    else if k ≤ -1 then C * (l₀ ^ 2) ^ dg * l₀ ^ ((k : ℝ) * (κ - 1 - dg))
    else Bmid
  have hu_sum : Summable u := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · rw [← summable_nat_add_iff 2]
      refine ((summable_geometric_of_lt_one hr₁0 hr₁1).mul_left
        (C * (l₀ ^ 2) ^ θ * r₁ ^ 2)).congr fun n => ?_
      have hk2 : (2 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) := by omega
      simp only [u, hk2, ↓reduceIte]
      have hcast : (((n + 2 : ℕ) : ℤ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast,
        show ((n : ℝ) + 2) * (κ - 1 - θ) = (κ - 1 - θ) * ((2 : ℕ) : ℝ) + (κ - 1 - θ) * (n : ℝ)
          from by push_cast; ring,
        Real.rpow_add hl₀0, Real.rpow_mul hl₀0.le, Real.rpow_natCast,
        Real.rpow_mul hl₀0.le, Real.rpow_natCast]
      ring
    · refine ((summable_geometric_of_lt_one hr₂0 hr₂1).mul_left
        (C * (l₀ ^ 2) ^ dg * r₂)).congr fun n => ?_
      have hk1 : ¬ ((2 : ℤ) ≤ -((n : ℤ) + 1)) := by omega
      have hk2 : -((n : ℤ) + 1) ≤ (-1 : ℤ) := by omega
      simp only [u, hk1, hk2, ↓reduceIte]
      have hcast : ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n : ℝ) + 1) := by push_cast; ring
      rw [hcast,
        show -((n : ℝ) + 1) * (κ - 1 - dg) = (dg - (κ - 1)) + (dg - (κ - 1)) * (n : ℝ) from by ring,
        Real.rpow_add hl₀0, Real.rpow_mul hl₀0.le, Real.rpow_natCast]
      ring
  have hG_box : ∀ x : ℝ, |x| ≤ l₀ ^ 2 → |G x| ≤ C * (1 + (l₀ ^ 2) ^ dg) := by
    intro x hx
    rcases le_or_gt |x| 1 with hx1 | hx1
    · calc |G x| ≤ C * |x| ^ θ := hsmall x hx1
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one (abs_nonneg x) hx1 hθ0.le) hC0
        _ ≤ C * (1 + (l₀ ^ 2) ^ dg) :=
            mul_le_mul_of_nonneg_left
              (by have : (0 : ℝ) ≤ (l₀ ^ 2) ^ dg := Real.rpow_nonneg (sq_nonneg l₀) _; linarith) hC0
    · calc |G x| ≤ C * |x| ^ dg := hlarge x hx1.le
        _ ≤ C * (l₀ ^ 2) ^ dg := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg x) hx hdg0) hC0
        _ ≤ C * (1 + (l₀ ^ 2) ^ dg) :=
            mul_le_mul_of_nonneg_left (by linarith) hC0
  have hcont_S₀ : ContinuousOn (lacunarySum l₀ κ G) S₀ := by
    unfold lacunarySum
    refine continuousOn_tsum
      (fun k => (continuous_const.mul (hG_cont.comp (continuous_const.mul continuous_id))).continuousOn)
      hu_sum fun k τ hτ => ?_
    rw [Real.norm_eq_abs]
    by_cases hk2 : (2 : ℤ) ≤ k
    · simp only [u, hk2, ↓reduceIte]
      have hle1 : l₀ ^ (-(k : ℝ)) * |τ| ≤ 1 := by
        rw [rpow_neg_mul_le_one_iff hl₀0]
        refine le_trans hτ.2 ?_
        rw [show l₀ ^ 2 = l₀ ^ ((2 : ℕ) : ℝ) from (Real.rpow_natCast l₀ 2).symm]
        exact Real.rpow_le_rpow_of_exponent_le hl₀.le (by exact_mod_cast hk2)
      refine (abs_lacunary_term_small (κ := κ) hl₀ hsmall hle1).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg τ) hτ.2 hθ0.le) hC0)
        (Real.rpow_nonneg hl₀0.le _)
    · by_cases hkm1 : k ≤ (-1 : ℤ)
      · simp only [u, hk2, hkm1, ↓reduceIte]
        have hge1 : 1 ≤ l₀ ^ (-(k : ℝ)) * |τ| := by
          rw [one_le_rpow_neg_mul_iff hl₀0]
          refine le_trans ?_ hτ.1
          rw [ ← Real.rpow_neg_one l₀]
          exact Real.rpow_le_rpow_of_exponent_le hl₀.le (by exact_mod_cast hkm1)
        refine (abs_lacunary_term_large (κ := κ) hl₀ hlarge hge1).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg τ) hτ.2 hdg0) hC0)
          (Real.rpow_nonneg hl₀0.le _)
      · simp only [u, hk2, hkm1, ↓reduceIte]
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · simp only [Int.cast_zero, zero_mul, Real.rpow_zero, one_mul, neg_zero]
          calc |G τ| ≤ C * (1 + (l₀ ^ 2) ^ dg) := hG_box τ hτ.2
            _ ≤ C * (1 + (l₀ ^ 2) ^ dg) * (1 + l₀ ^ (κ - 1)) := by
                have : (0 : ℝ) ≤ l₀ ^ (κ - 1) := Real.rpow_nonneg hl₀0.le _
                nlinarith [show (0 : ℝ) ≤ C * (1 + (l₀ ^ 2) ^ dg) from by positivity]
        · simp only [Int.cast_one, one_mul]
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl₀0 _)]
          have hx_le : |l₀ ^ (-(1 : ℝ)) * τ| ≤ l₀ ^ 2 := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl₀0 _)]
            have hle1 : l₀ ^ (-(1 : ℝ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hl₀.le (by norm_num)
            nlinarith [abs_nonneg τ, hτ.2]
          calc l₀ ^ (κ - 1) * |G (l₀ ^ (-(1 : ℝ)) * τ)|
              ≤ (1 + l₀ ^ (κ - 1)) * (C * (1 + (l₀ ^ 2) ^ dg)) :=
                mul_le_mul (by linarith) (hG_box _ hx_le) (abs_nonneg _) (by positivity)
            _ = Bmid := by simp only [Bmid]; ring
  -- Now prove `ContinuousAt` at every point of `ℝ`
  rw [continuous_iff_continuousAt]
  intro τ₀
  by_cases hτ₀ : τ₀ = 0
  · subst hτ₀
    have hf0 : lacunarySum l₀ κ G 0 = 0 := by
      unfold lacunarySum
      convert tsum_zero with k
      rw [mul_zero, hG0, mul_zero]
    rw [ContinuousAt, hf0]
    refine squeeze_zero_norm' (a := fun τ : ℝ => M₀ * |τ| ^ (κ - 1))
      (Eventually.of_forall fun τ => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact hbd_hom τ
    · have h1 : Tendsto (fun τ : ℝ => |τ| ^ (κ - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun τ : ℝ => |τ| ^ (κ - 1)) :=
          continuous_abs.rpow_const fun _ => Or.inr hκ1.le
        simpa [Real.zero_rpow hκ1.ne'] using hc.tendsto 0
      simpa using h1.const_mul M₀
  · have hT : 0 < |τ₀| := abs_pos.2 hτ₀
    have hlog : 0 < Real.log l₀ := Real.log_pos hl₀
    set m : ℤ := ⌊Real.log |τ₀| / Real.log l₀⌋
    set u₀ : ℝ := l₀ ^ (-(m : ℝ)) * τ₀
    have hm_le : (m : ℝ) * Real.log l₀ ≤ Real.log |τ₀| :=
      (le_div_iff₀ hlog).1 (Int.floor_le _)
    have hm_lt : Real.log |τ₀| < ((m : ℝ) + 1) * Real.log l₀ :=
      (div_lt_iff₀ hlog).1 (Int.lt_floor_add_one _)
    have hl₀m_le : l₀ ^ (m : ℝ) ≤ |τ₀| := by
      rw [Real.rpow_def_of_pos hl₀0, ← Real.exp_log hT, mul_comm (Real.log l₀)]
      exact Real.exp_le_exp.2 hm_le
    have hl₀m_lt : |τ₀| < l₀ ^ (m : ℝ) * l₀ := by
      have hlt : |τ₀| < l₀ ^ ((m : ℝ) + 1) := by
        rw [Real.rpow_def_of_pos hl₀0, ← Real.exp_log hT, mul_comm (Real.log l₀)]
        exact Real.exp_lt_exp.2 hm_lt
      rwa [Real.rpow_add hl₀0, Real.rpow_one] at hlt
    have hu₀_abs : |u₀| = l₀ ^ (-(m : ℝ)) * |τ₀| := by
      simp only [u₀, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl₀0 _)]
    have hu₀_lo : l₀⁻¹ < |u₀| := by
      have h1 : (1 : ℝ) ≤ |u₀| := by
        rw [hu₀_abs, one_le_rpow_neg_mul_iff hl₀0]
        exact hl₀m_le
      have hinv : l₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl₀
      linarith
    have hu₀_hi : |u₀| < l₀ ^ 2 := by
      have h2 : |u₀| < l₀ := by
        rw [hu₀_abs, Real.rpow_neg hl₀0.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hl₀0 _)]
        exact hl₀m_lt
      have hsq : l₀ < l₀ ^ 2 := by nlinarith
      linarith
    have hS₀_nhds : S₀ ∈ 𝓝 u₀ :=
      (continuous_abs.tendsto u₀) (Icc_mem_nhds hu₀_lo hu₀_hi)
    have hcont_u₀ : ContinuousAt (lacunarySum l₀ κ G) u₀ :=
      hcont_S₀.continuousAt hS₀_nhds
    have hscale : lacunarySum l₀ κ G =
        fun τ : ℝ => l₀ ^ ((m : ℝ) * (κ - 1)) * lacunarySum l₀ κ G (l₀ ^ (-(m : ℝ)) * τ) := by
      funext τ
      have hτ_eq : τ = l₀ ^ (m : ℝ) * (l₀ ^ (-(m : ℝ)) * τ) := by
        rw [← mul_assoc, ← Real.rpow_add hl₀0, add_neg_cancel, Real.rpow_zero, one_mul]
      nth_rewrite 1 [hτ_eq]
      exact lacunarySum_homogeneous_zpow hl₀ G m (l₀ ^ (-(m : ℝ)) * τ)
    rw [hscale]
    have hmul_cont : ContinuousAt (fun τ : ℝ => l₀ ^ (-(m : ℝ)) * τ) τ₀ :=
      (continuous_const.mul continuous_id).continuousAt
    exact continuousAt_const.mul
      (ContinuousAt.comp (g := lacunarySum l₀ κ G)
        (f := fun τ : ℝ => l₀ ^ (-(m : ℝ)) * τ) hcont_u₀ hmul_cont)

private lemma exists_lacunarySum_one_neg {κ θ dg C : ℝ} (_hC0 : 0 ≤ C) {G : ℝ → ℝ}
    (hG1 : G 1 < 0)
    (hsmall : ∀ x : ℝ, |x| ≤ 1 → |G x| ≤ C * |x| ^ θ)
    (hlarge : ∀ x : ℝ, 1 ≤ |x| → |G x| ≤ C * |x| ^ dg)
    (hdg : dg < κ - 1) (hθ : κ - 1 < θ) :
    ∃ l₀ : ℝ, 1 < l₀ ∧ lacunarySum l₀ κ G 1 < 0 := by
  have hlim1 : Tendsto (fun l₀ : ℝ => l₀ ^ (-(θ - (κ - 1)))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hlim2 : Tendsto (fun l₀ : ℝ => l₀ ^ (-((κ - 1) - dg))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hlim : Tendsto
      (fun l₀ : ℝ =>
        G 1 + C * (l₀ ^ (-(θ - (κ - 1))) / (1 - l₀ ^ (-(θ - (κ - 1)))))
          + C * (l₀ ^ (-((κ - 1) - dg)) / (1 - l₀ ^ (-((κ - 1) - dg)))))
      atTop (𝓝 (G 1)) := by
    have hq1 : Tendsto
        (fun l₀ : ℝ => l₀ ^ (-(θ - (κ - 1))) / (1 - l₀ ^ (-(θ - (κ - 1)))))
        atTop (𝓝 (0 / (1 - 0))) :=
      hlim1.div (tendsto_const_nhds.sub hlim1) (by norm_num)
    have hq2 : Tendsto
        (fun l₀ : ℝ => l₀ ^ (-((κ - 1) - dg)) / (1 - l₀ ^ (-((κ - 1) - dg))))
        atTop (𝓝 (0 / (1 - 0))) :=
      hlim2.div (tendsto_const_nhds.sub hlim2) (by norm_num)
    simpa using (tendsto_const_nhds.add (hq1.const_mul C)).add (hq2.const_mul C)
  have hev := (eventually_gt_atTop (1 : ℝ)).and (hlim.eventually (gt_mem_nhds hG1))
  obtain ⟨l₀, hl₀, hlt0⟩ := hev.exists
  refine ⟨l₀, hl₀, lt_of_le_of_lt ?_ hlt0⟩
  have hl₀0 : (0 : ℝ) < l₀ := by linarith
  set r₁ : ℝ := l₀ ^ (κ - 1 - θ)
  set r₂ : ℝ := l₀ ^ (dg - (κ - 1))
  have hr₁_eq : l₀ ^ (-(θ - (κ - 1))) = r₁ := by simp only [r₁]; congr 1; ring
  have hr₂_eq : l₀ ^ (-((κ - 1) - dg)) = r₂ := by simp only [r₂]; congr 1; ring
  rw [hr₁_eq, hr₂_eq]
  have hr₁0 : 0 ≤ r₁ := Real.rpow_nonneg hl₀0.le _
  have hr₁1 : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
  have hr₂0 : 0 ≤ r₂ := Real.rpow_nonneg hl₀0.le _
  have hr₂1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
  set h : ℤ → ℝ := fun k => l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * 1)
  have hsum : Summable h := summable_lacunary hl₀ hsmall hlarge hdg hθ one_ne_zero
  have hsum_pos : Summable (fun n : ℕ => h ((n : ℤ) + 1)) :=
    hsum.comp_injective fun _ _ h' => by omega
  have hsum_neg : Summable (fun n : ℕ => h (-((n : ℤ) + 1))) :=
    hsum.comp_injective fun _ _ h' => by omega
  change ∑' k : ℤ, h k ≤ G 1 + C * (r₁ / (1 - r₁)) + C * (r₂ / (1 - r₂))
  rw [tsum_of_add_one_of_neg_add_one hsum_pos hsum_neg]
  have hh0 : h 0 = G 1 := by
    simp [h]
  have hpos_bd : ∀ n : ℕ, h ((n : ℤ) + 1) ≤ (C * r₁) * r₁ ^ n := by
    intro n
    have hcast : (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hle1 : l₀ ^ (-(((n : ℤ) + 1 : ℤ) : ℝ)) * |(1 : ℝ)| ≤ 1 := by
      rw [hcast, abs_one, mul_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos hl₀.le
        (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
    have hb := (le_abs_self _).trans (abs_lacunary_term_small (κ := κ) hl₀ hsmall hle1)
    refine hb.trans_eq ?_
    rw [abs_one, Real.one_rpow, mul_one, hcast,
      show ((n : ℝ) + 1) * (κ - 1 - θ) = (κ - 1 - θ) + (κ - 1 - θ) * (n : ℝ) from by ring,
      Real.rpow_add hl₀0, Real.rpow_mul hl₀0.le, Real.rpow_natCast]
    ring
  have hneg_bd : ∀ n : ℕ, h (-((n : ℤ) + 1)) ≤ (C * r₂) * r₂ ^ n := by
    intro n
    have hcast : ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n : ℝ) + 1) := by push_cast; ring
    have hge1 : 1 ≤ l₀ ^ (-((-((n : ℤ) + 1) : ℤ) : ℝ)) * |(1 : ℝ)| := by
      rw [hcast, neg_neg, abs_one, mul_one]
      exact Real.one_le_rpow hl₀.le (by positivity)
    have hb := (le_abs_self _).trans (abs_lacunary_term_large (κ := κ) hl₀ hlarge hge1)
    refine hb.trans_eq ?_
    rw [abs_one, Real.one_rpow, mul_one, hcast,
      show -((n : ℝ) + 1) * (κ - 1 - dg) = (dg - (κ - 1)) + (dg - (κ - 1)) * (n : ℝ) from by ring,
      Real.rpow_add hl₀0, Real.rpow_mul hl₀0.le, Real.rpow_natCast]
    ring
  have ht1 : ∑' n : ℕ, h ((n : ℤ) + 1) ≤ C * (r₁ / (1 - r₁)) := by
    refine (hsum_pos.tsum_le_tsum hpos_bd
      ((summable_geometric_of_lt_one hr₁0 hr₁1).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr₁0 hr₁1]
    ring
  have ht2 : ∑' n : ℕ, h (-((n : ℤ) + 1)) ≤ C * (r₂ / (1 - r₂)) := by
    refine (hsum_neg.tsum_le_tsum hneg_bd
      ((summable_geometric_of_lt_one hr₂0 hr₂1).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr₂0 hr₂1]
    ring
  linarith

/-- Single-interval Euler identity on `(-σ, 1)`. -/
private lemma integral_eulerKernel_cpow_sub {α₁ α₂ σ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hσ : 0 < σ) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ τ in Ioo (-σ) 1,
        (eulerKernel α₁ α₂ (-σ) 1 τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
      = (z + (σ : ℂ)) ^ ((-α₁ : ℝ) : ℂ) * (z - 1) ^ ((-α₂ : ℝ) : ℂ) := by
  have hst : -σ < (1 : ℝ) := by linarith
  have hd : 0 < 1 + σ := by linarith
  have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos h₁ h₂
  rw [integral_Ioo_eq_integral_Ioo_unit hst]
  have hcong : ∀ u ∈ Ioo (0 : ℝ) 1,
      ((1 : ℝ) - -σ) •
          ((eulerKernel α₁ α₂ (-σ) 1 (-σ + u * (1 - -σ)) : ℂ) *
            (z - ((-σ + u * (1 - -σ) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ))
        = (((eulerBeta α₁ α₂)⁻¹ : ℝ) : ℂ) *
            ((betaDensity α₂ α₁ u : ℂ) *
              (z - ((-σ + u * (1 - -σ) : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hpow : (1 + σ) * ((1 + σ) ^ (α₂ - 1) * (1 + σ) ^ (α₁ - 1)) *
        (1 + σ) ^ (1 - (α₁ + α₂)) = 1 := by
      rw [← Real.rpow_add hd]
      nth_rewrite 1 [show (1 + σ) = (1 + σ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hd, ← Real.rpow_add hd,
        show (1 : ℝ) + ((α₂ - 1) + (α₁ - 1)) + (1 - (α₁ + α₂)) = 0 from by ring,
        Real.rpow_zero]
    have hreal : (1 - -σ) * eulerKernel α₁ α₂ (-σ) 1 (-σ + u * (1 - -σ))
        = (eulerBeta α₁ α₂)⁻¹ * betaDensity α₂ α₁ u := by
      unfold eulerKernel betaDensity
      rw [show (1 : ℝ) - -σ = 1 + σ from by ring,
        show -σ + u * (1 + σ) - -σ = u * (1 + σ) from by ring,
        show (1 : ℝ) - (-σ + u * (1 + σ)) = (1 - u) * (1 + σ) from by ring,
        Real.mul_rpow hu0.le hd.le, Real.mul_rpow hu1.le hd.le]
      calc (1 + σ) * ((eulerBeta α₁ α₂)⁻¹ *
            ((u ^ (α₂ - 1) * (1 + σ) ^ (α₂ - 1)) *
              ((1 - u) ^ (α₁ - 1) * (1 + σ) ^ (α₁ - 1))) *
            (1 + σ) ^ (1 - (α₁ + α₂)))
          = (eulerBeta α₁ α₂)⁻¹ * (u ^ (α₂ - 1) * (1 - u) ^ (α₁ - 1)) *
              ((1 + σ) * ((1 + σ) ^ (α₂ - 1) * (1 + σ) ^ (α₁ - 1)) *
                (1 + σ) ^ (1 - (α₁ + α₂))) := by ring
        _ = (eulerBeta α₁ α₂)⁻¹ * (u ^ (α₂ - 1) * (1 - u) ^ (α₁ - 1)) := by
              rw [hpow, mul_one]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hreal,
      Complex.ofReal_mul, mul_assoc]
  rw [setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1)) hcong,
    integral_const_mul, integral_betaDensity_segment_of_im_ne_zero h₁ h₂ (-σ) 1 hz,
    eulerBeta_comm h₂ h₁, show z - ((-σ : ℝ) : ℂ) = z + (σ : ℂ) from by push_cast; ring,
    show ((1 : ℝ) : ℂ) = 1 from by norm_num]
  have hcancel : (((eulerBeta α₁ α₂)⁻¹ : ℝ) : ℂ) * (eulerBeta α₁ α₂ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hB.ne', Complex.ofReal_one]
  calc (((eulerBeta α₁ α₂)⁻¹ : ℝ) : ℂ) *
        ((eulerBeta α₁ α₂ : ℂ) * (z + (σ : ℂ)) ^ ((-α₁ : ℝ) : ℂ) *
          (z - 1) ^ ((-α₂ : ℝ) : ℂ))
      = ((((eulerBeta α₁ α₂)⁻¹ : ℝ) : ℂ) * (eulerBeta α₁ α₂ : ℂ)) *
          ((z + (σ : ℂ)) ^ ((-α₁ : ℝ) : ℂ) * (z - 1) ^ ((-α₂ : ℝ) : ℂ)) := by ring
    _ = (z + (σ : ℂ)) ^ ((-α₁ : ℝ) : ℂ) * (z - 1) ^ ((-α₂ : ℝ) : ℂ) := by
          rw [hcancel, one_mul]

private lemma integrable_oneAtomKernel_mul_weight {α₁ α₂ a : ℝ} (h₁ : 1 < α₁) (h₂ : 1 < α₂)
    (ha0 : 0 < a) (haα : a < α₁) :
    Integrable (fun τ : ℝ => oneAtomKernel α₁ α₂ a τ * weight (α₁ + α₂) τ) := by
  have hB : 0 < eulerBeta α₁ α₂ := eulerBeta_pos (by linarith) (by linarith)
  set CK : ℝ := (eulerBeta α₁ α₂)⁻¹ * 2 ^ (α₁ - 1) / (α₁ - a)
  have hCK0 : 0 ≤ CK := by
    have : 0 < α₁ - a := by linarith
    positivity
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_oneAtomKernel h₁ h₂ ha0 haα).continuousOn
  set M' : ℝ := max 0 M
  have hM'0 : 0 ≤ M' := le_max_left 0 M
  have hw_int : Integrable (weight (α₁ + α₂)) := by
    have h := integrable_abs_rpow_mul_weight (κ := 1) (N := α₁ + α₂) one_pos (by linarith)
    refine h.congr (Eventually.of_forall fun τ => ?_)
    simp
  have hr_int : Integrable (fun τ : ℝ => |τ| ^ (a - 1) * weight (α₁ + α₂) τ) :=
    integrable_abs_rpow_mul_weight ha0 (by linarith)
  have hmaj : Integrable (fun τ : ℝ =>
      M' * weight (α₁ + α₂) τ + CK * (|τ| ^ (a - 1) * weight (α₁ + α₂) τ)) :=
    (hw_int.const_mul M').add (hr_int.const_mul CK)
  refine hmaj.mono'
    ((continuous_oneAtomKernel h₁ h₂ ha0 haα).mul (continuous_weight _)).aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  have hKnn : 0 ≤ oneAtomKernel α₁ α₂ a τ := by
    rw [oneAtomKernel_eq_integral_Ioi h₁ h₂ a τ]
    exact setIntegral_nonneg (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      fun σ hσ => oneAtomIntegrand_nonneg h₁ h₂ a τ hσ
  have hwnn : 0 ≤ weight (α₁ + α₂) τ := weight_nonneg _ τ
  rw [Real.norm_of_nonneg (mul_nonneg hKnn hwnn)]
  rcases le_or_gt |τ| 1 with hle1 | hgt1
  · have hMτ : oneAtomKernel α₁ α₂ a τ ≤ M' := by
      have h := hM τ (abs_le.1 hle1)
      rw [Real.norm_of_nonneg hKnn] at h
      exact le_trans h (le_max_right 0 M)
    have hnn2 : 0 ≤ CK * (|τ| ^ (a - 1) * weight (α₁ + α₂) τ) :=
      mul_nonneg hCK0 (mul_nonneg (Real.rpow_nonneg (abs_nonneg τ) _) hwnn)
    nlinarith [mul_le_mul_of_nonneg_right hMτ hwnn]
  · by_cases hτlt1 : τ < 1
    · rcases le_or_gt 0 τ with hτnn | hτneg
      · exfalso; rw [abs_of_nonneg hτnn] at hgt1; linarith
      · have hτ0 : 0 < |τ| := lt_trans zero_lt_one hgt1
        have habsτ : -τ = |τ| := (abs_of_neg hτneg).symm
        have hmax : max 0 (-τ) = |τ| := by rw [habsτ, max_eq_right hτ0.le]
        have hK_le : oneAtomKernel α₁ α₂ a τ ≤ CK * |τ| ^ (a - 1) := by
          simp only [oneAtomKernel, hτlt1, ↓reduceIte, hmax]
          have h1τ_pos : 0 < 1 - τ := by linarith
          have h1τ_pow : (1 - τ) ^ (α₁ - 1) ≤ 2 ^ (α₁ - 1) * |τ| ^ (α₁ - 1) := by
            calc (1 - τ) ^ (α₁ - 1) ≤ (2 * |τ|) ^ (α₁ - 1) :=
                  Real.rpow_le_rpow h1τ_pos.le (by linarith) (by linarith)
              _ = 2 ^ (α₁ - 1) * |τ| ^ (α₁ - 1) :=
                  Real.mul_rpow (by norm_num) hτ0.le
          have hmaj_σ : IntegrableOn
              (fun σ : ℝ => (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |τ| ^ (α₁ - 1)) *
                σ ^ (a - 1 - α₁)) (Ioi |τ|) :=
            (integrableOn_Ioi_rpow_of_lt (by linarith) hτ0).const_mul _
          have hf_meas : AEStronglyMeasurable
              (fun σ : ℝ => σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 τ)
              (volume.restrict (Ioi |τ|)) := by
            unfold eulerKernel
            exact (by fun_prop : Measurable _).aestronglyMeasurable
          have hfg : ∀ σ ∈ Ioi |τ|,
              0 ≤ σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 τ ∧
                σ ^ (a - 1) * eulerKernel α₁ α₂ (-σ) 1 τ
                  ≤ (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |τ| ^ (α₁ - 1)) *
                      σ ^ (a - 1 - α₁) := by
            intro σ hσ
            have hστ : |τ| < σ := hσ
            have hσ0 : 0 < σ := lt_trans hτ0 hστ
            have hτσ : 0 < τ + σ := by linarith
            refine ⟨mul_nonneg (Real.rpow_nonneg hσ0.le _)
              (eulerKernel_nonneg (by linarith) (by linarith) (by linarith) ⟨by linarith, hτlt1⟩),
              ?_⟩
            have hp1 : (τ - -σ) ^ (α₂ - 1) ≤ (1 + σ) ^ (α₂ - 1) := by
              rw [show τ - -σ = τ + σ from by ring]
              exact Real.rpow_le_rpow hτσ.le (by linarith) (by linarith)
            have hp2 : (1 + σ) ^ (α₂ - 1) * (1 - -σ) ^ (1 - (α₁ + α₂)) ≤ σ ^ (-α₁) := by
              rw [show (1 : ℝ) - -σ = 1 + σ from by ring,
                ← Real.rpow_add (by linarith : (0 : ℝ) < 1 + σ),
                show (α₂ - 1) + (1 - (α₁ + α₂)) = -α₁ from by ring]
              exact Real.rpow_le_rpow_of_nonpos hσ0 (by linarith) (by linarith)
            have hp3 : σ ^ (a - 1) * σ ^ (-α₁) = σ ^ (a - 1 - α₁) := by
              rw [← Real.rpow_add hσ0]; congr 1
            unfold eulerKernel
            calc σ ^ (a - 1) * ((eulerBeta α₁ α₂)⁻¹ *
                  ((τ - -σ) ^ (α₂ - 1) * (1 - τ) ^ (α₁ - 1)) * (1 - -σ) ^ (1 - (α₁ + α₂)))
                = (eulerBeta α₁ α₂)⁻¹ * (1 - τ) ^ (α₁ - 1) * σ ^ (a - 1) *
                    ((τ - -σ) ^ (α₂ - 1) * (1 - -σ) ^ (1 - (α₁ + α₂))) := by ring
              _ ≤ (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |τ| ^ (α₁ - 1)) * σ ^ (a - 1) *
                    ((1 + σ) ^ (α₂ - 1) * (1 - -σ) ^ (1 - (α₁ + α₂))) := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left h1τ_pow (inv_nonneg.2 hB.le))
                      (Real.rpow_nonneg hσ0.le _))
                    (mul_le_mul_of_nonneg_right hp1
                      (by rw [show (1 : ℝ) - -σ = 1 + σ from by ring]; positivity))
                    (by rw [show τ - -σ = τ + σ from by ring,
                      show (1 : ℝ) - -σ = 1 + σ from by ring]; positivity)
                    (by positivity)
              _ ≤ (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |τ| ^ (α₁ - 1)) * σ ^ (a - 1) *
                    σ ^ (-α₁) := mul_le_mul_of_nonneg_left hp2 (by positivity)
              _ = (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |τ| ^ (α₁ - 1)) *
                    (σ ^ (a - 1) * σ ^ (-α₁)) := by ring
              _ = (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |τ| ^ (α₁ - 1)) *
                    σ ^ (a - 1 - α₁) := by rw [hp3]
          have hmono := setIntegral_mono_subset
            (measurableSet_Ioi : MeasurableSet (Ioi |τ|))
            (measurableSet_Ioi : MeasurableSet (Ioi |τ|)) Subset.rfl
            hf_meas hmaj_σ hfg (fun σ hσ => by
              have hσ0 : 0 < σ := lt_trans hτ0 hσ; positivity)
          refine hmono.trans_eq ?_
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hτ0,
            show a - 1 - α₁ + 1 = -(α₁ - a) from by ring, neg_div_neg_eq]
          have hτpow : |τ| ^ (α₁ - 1) * |τ| ^ (-(α₁ - a)) = |τ| ^ (a - 1) := by
            rw [← Real.rpow_add hτ0]; congr 1; ring
          calc (eulerBeta α₁ α₂)⁻¹ * (2 ^ (α₁ - 1) * |τ| ^ (α₁ - 1)) *
                (|τ| ^ (-(α₁ - a)) / (α₁ - a))
              = CK * (|τ| ^ (α₁ - 1) * |τ| ^ (-(α₁ - a))) := by simp only [CK]; ring
            _ = CK * |τ| ^ (a - 1) := by rw [hτpow]
        have hnn1 : 0 ≤ M' * weight (α₁ + α₂) τ := mul_nonneg hM'0 hwnn
        have hmul := mul_le_mul_of_nonneg_right hK_le hwnn
        linarith
    · simp only [oneAtomKernel, hτlt1, ↓reduceIte, zero_mul]
      exact add_nonneg (mul_nonneg hM'0 hwnn)
        (mul_nonneg hCK0 (mul_nonneg (Real.rpow_nonneg (abs_nonneg τ) _) hwnn))

/-- **One-atom transform identity (`K_a`)** on the upper half plane. -/
theorem integrable_and_integral_oneAtomKernel_cpow_sub {α₁ α₂ a : ℝ}
    (h₁ : 1 < α₁) (h₂ : 1 < α₂) (ha0 : 0 < a) (haα : a < α₁)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun τ : ℝ =>
        (oneAtomKernel α₁ α₂ a τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) ∧
      ∫ τ : ℝ, (oneAtomKernel α₁ α₂ a τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
        = (eulerBeta a (α₁ - a) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ) *
            (z - 1) ^ ((-α₂ : ℝ) : ℂ) := by
  have hN0 : 0 < α₁ + α₂ := by linarith
  have hK_int : Integrable (fun τ : ℝ =>
      (oneAtomKernel α₁ α₂ a τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) := by
    refine ((integrable_oneAtomKernel_mul_weight h₁ h₂ ha0 haα).const_mul
      (kappa z ^ (α₁ + α₂))).mono' ?_ (Eventually.of_forall fun τ => ?_)
    · exact ((Complex.continuous_ofReal.comp (continuous_oneAtomKernel h₁ h₂ ha0 haα)).mul
        (continuous_cpow_sub hz.ne' _)).aestronglyMeasurable
    · have hKnn : 0 ≤ oneAtomKernel α₁ α₂ a τ := by
        rw [oneAtomKernel_eq_integral_Ioi h₁ h₂ a τ]
        exact setIntegral_nonneg (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
          fun σ hσ => oneAtomIntegrand_nonneg h₁ h₂ a τ hσ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hKnn]
      calc oneAtomKernel α₁ α₂ a τ * ‖(z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)‖
          ≤ oneAtomKernel α₁ α₂ a τ * (kappa z ^ (α₁ + α₂) * weight (α₁ + α₂) τ) :=
            mul_le_mul_of_nonneg_left (norm_cpow_sub_le hN0.le hz.ne' τ) hKnn
        _ = kappa z ^ (α₁ + α₂) * (oneAtomKernel α₁ α₂ a τ * weight (α₁ + α₂) τ) := by ring
  refine ⟨hK_int, ?_⟩
  set μσ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  set F : ℝ → ℝ → ℂ := fun τ σ =>
    (oneAtomIntegrand α₁ α₂ a τ σ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm1 : Measurable (fun p : ℝ × ℝ => (oneAtomIntegrand α₁ α₂ a p.1 p.2 : ℂ)) := by
      unfold oneAtomIntegrand
      fun_prop
    have hm2 : Measurable (fun p : ℝ × ℝ => (z - (p.1 : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) :=
      ((continuous_cpow_sub hz.ne' _).comp continuous_fst).measurable
    exact hm1.mul hm2
  have hσ_int : ∀ τ : ℝ, Integrable (fun σ : ℝ => oneAtomIntegrand α₁ α₂ a τ σ) μσ := by
    intro τ
    have hmaj : Integrable
        (fun σ : ℝ => (eulerBeta α₁ α₂)⁻¹ * (1 + |τ|) ^ (α₁ - 1) *
          (σ ^ (a - 1) * (1 + σ) ^ (-(a + (α₁ - a))))) μσ :=
      (integrableOn_rpow_mul_one_add_rpow ha0 (sub_pos.2 haα)).const_mul _
    refine hmaj.mono' (measurable_oneAtomIntegrand_sigma α₁ α₂ a τ).aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))).mono fun σ hσ => ?_)
    rw [Real.norm_of_nonneg (oneAtomIntegrand_nonneg h₁ h₂ a τ hσ)]
    exact oneAtomIntegrand_le_majorant h₁ h₂ a le_rfl (abs_nonneg τ) hσ
  have hF_prod : Integrable (Function.uncurry F) (volume.prod μσ) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun τ => ?_, ?_⟩
    · exact ((Complex.ofRealCLM.integrable_comp (hσ_int τ)).mul_const
        ((z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)))
    · have hnorm_eq : ∀ τ : ℝ,
          ∫ σ, ‖F τ σ‖ ∂μσ =
            oneAtomKernel α₁ α₂ a τ * ‖(z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)‖ := by
        intro τ
        have hcong : ∀ σ ∈ Ioi (0 : ℝ),
            ‖F τ σ‖ =
              oneAtomIntegrand α₁ α₂ a τ σ * ‖(z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)‖ := by
          intro σ hσ
          simp only [F, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (oneAtomIntegrand_nonneg h₁ h₂ a τ hσ)]
        rw [setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hcong,
          integral_mul_const, ← oneAtomKernel_eq_integral_Ioi h₁ h₂ a τ]
      refine hK_int.norm.congr (Eventually.of_forall fun τ => ?_)
      have hKnn : 0 ≤ oneAtomKernel α₁ α₂ a τ := by
        rw [oneAtomKernel_eq_integral_Ioi h₁ h₂ a τ]
        exact setIntegral_nonneg (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
          fun σ hσ => oneAtomIntegrand_nonneg h₁ h₂ a τ hσ
      dsimp only [Function.uncurry]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hKnn, (hnorm_eq τ).symm]
  have hLHS : (∫ τ : ℝ, ∫ σ, F τ σ ∂μσ)
      = ∫ τ : ℝ, (oneAtomKernel α₁ α₂ a τ : ℂ) *
          (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [F, μσ, integral_mul_const, integral_complex_ofReal,
      ← oneAtomKernel_eq_integral_Ioi h₁ h₂ a τ]
  rw [← hLHS, integral_integral_swap hF_prod]
  have hRHS_inner : ∀ σ ∈ Ioi (0 : ℝ),
      (∫ τ : ℝ, F τ σ)
        = ((σ : ℂ) ^ ((a - 1 : ℝ) : ℂ) * (z + (σ : ℂ)) ^ ((-α₁ : ℝ) : ℂ)) *
            (z - 1) ^ ((-α₂ : ℝ) : ℂ) := by
    intro σ hσ
    have hσ0 : 0 < σ := hσ
    have hind : (fun τ : ℝ => F τ σ) =
        Set.indicator (Ioo (-σ) 1)
          (fun τ : ℝ => ((σ ^ (a - 1) : ℝ) : ℂ) *
            ((eulerKernel α₁ α₂ (-σ) 1 τ : ℂ) *
              (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ))) := by
      funext τ
      by_cases hmem : τ ∈ Ioo (-σ) 1
      · rw [Set.indicator_of_mem hmem]
        simp only [F]
        rw [oneAtomIntegrand_eq_eulerKernel hmem.2 (by linarith [hmem.1]),
          Complex.ofReal_mul, mul_assoc]
      · simp only [Set.indicator, hmem, ↓reduceIte, F]
        rcases lt_or_ge τ 1 with hτ1 | hτ1
        · have hle : σ ≤ -τ := by
            by_contra hcon
            exact hmem ⟨by linarith, hτ1⟩
          rw [oneAtomIntegrand_eq_zero_of_le_neg h₂ α₁ a τ hle, Complex.ofReal_zero, zero_mul]
        · rw [oneAtomIntegrand_eq_zero_of_ge_one h₁ α₂ a hτ1 σ, Complex.ofReal_zero, zero_mul]
    rw [hind, MeasureTheory.integral_indicator (measurableSet_Ioo : MeasurableSet (Ioo (-σ) 1)),
      integral_const_mul,
      integral_eulerKernel_cpow_sub (by linarith) (by linarith) hσ0 hz.ne',
      Complex.ofReal_cpow hσ0.le, mul_assoc]
  rw [setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hRHS_inner,
    integral_mul_const,
    integral_Ioi_cpow_mul_add_cpow ha0 haα (Complex.mem_slitPlane_iff.2 (Or.inr hz.ne'))]

/-- **Subtracted one-atom transform identity (`G_a`)** on the upper half plane. -/
theorem integrable_and_integral_cornerDatum_cpow_sub {α₁ α₂ a : ℝ}
    (h₁ : 1 < α₁) (h₂ : 1 < α₂) (ha0 : 0 < a) (haα : a < α₁)
    {D : ℕ} (hDN : (D : ℝ) + 1 < α₁ + α₂) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun τ : ℝ =>
        (cornerDatum α₁ α₂ a D τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) ∧
      ∫ τ : ℝ, (cornerDatum α₁ α₂ a D τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
        = (eulerBeta a (α₁ - a) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ) *
            (z - 1) ^ ((-α₂ : ℝ) : ℂ) := by
  obtain ⟨hK_int, hK_eq⟩ := integrable_and_integral_oneAtomKernel_cpow_sub h₁ h₂ ha0 haα hz
  have hPdeg : ∀ k : ℕ, (cornerPoly α₁ α₂ a D).coeff k ≠ 0 → (k : ℝ) + 1 < α₁ + α₂ := by
    intro k hk
    have hkD : k ≤ D := by
      by_contra hgt
      exact hk (cornerPoly_coeff_eq_zero α₁ α₂ a (not_le.1 hgt))
    have hkDR : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hkD
    linarith
  obtain ⟨hP_int, hP_eq⟩ :=
    integrable_and_integral_polynomial_cpow_eq_zero hz.ne' (cornerPoly α₁ α₂ a D) hPdeg
  have hsub_eq : (fun τ : ℝ =>
      (cornerDatum α₁ α₂ a D τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ))
      = fun τ : ℝ =>
          (oneAtomKernel α₁ α₂ a τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
            - ((Polynomial.eval τ (cornerPoly α₁ α₂ a D) : ℝ) : ℂ) *
                (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ) := by
    funext τ
    simp only [cornerDatum, Complex.ofReal_sub, sub_mul]
  rw [hsub_eq]
  refine ⟨hK_int.sub hP_int, ?_⟩
  rw [integral_sub hK_int hP_int, hK_eq, hP_eq, sub_zero]

private lemma integrable_and_integral_rescaled_cornerDatum_cpow_sub {α₁ α₂ a b r : ℝ}
    (h₁ : 1 < α₁) (h₂ : 1 < α₂) (ha0 : 0 < a) (haα : a < α₁) (hr : 0 < r)
    {D : ℕ} (hDN : (D : ℝ) + 1 < α₁ + α₂) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun τ : ℝ =>
        ((r ^ (a + b - 1) * cornerDatum α₁ α₂ a D (r⁻¹ * τ) : ℝ) : ℂ) *
          (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) ∧
      ∫ τ : ℝ, ((r ^ (a + b - 1) * cornerDatum α₁ α₂ a D (r⁻¹ * τ) : ℝ) : ℂ) *
          (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
        = (eulerBeta a (α₁ - a) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ) *
            ((r ^ b : ℝ) : ℂ) * (z - (r : ℂ)) ^ ((-α₂ : ℝ) : ℂ) := by
  set w : ℂ := ((r⁻¹ : ℝ) : ℂ) * z
  have hrinv : 0 < r⁻¹ := inv_pos.2 hr
  have hw_im : 0 < w.im := by
    simp only [w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hrinv hz
  obtain ⟨hw_int, hw_eq⟩ := integrable_and_integral_cornerDatum_cpow_sub h₁ h₂ ha0 haα hDN hw_im
  have hpt : ∀ τ : ℝ,
      ((r ^ (a + b - 1) * cornerDatum α₁ α₂ a D (r⁻¹ * τ) : ℝ) : ℂ) *
          (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
        = ((r ^ (a + b - 1 - (α₁ + α₂)) : ℝ) : ℂ) *
            ((cornerDatum α₁ α₂ a D (r⁻¹ * τ) : ℂ) *
              (w - ((r⁻¹ * τ : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) := by
    intro τ
    have hzτ : z - (τ : ℂ) = (r : ℂ) * (w - ((r⁻¹ * τ : ℝ) : ℂ)) := by
      simp only [w, Complex.ofReal_mul]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      have hrinvC : ((r⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := Complex.ofReal_inv r
      rw [hrinvC]
      field_simp [hrC]
    have hwτ_ne : w - ((r⁻¹ * τ : ℝ) : ℂ) ≠ 0 := sub_ofReal_ne_zero hw_im.ne' _
    rw [hzτ, ofReal_mul_cpow hr hwτ_ne, ← Complex.ofReal_cpow hr.le, Complex.ofReal_mul]
    have hrpow : r ^ (a + b - 1) * r ^ (-(α₁ + α₂)) = r ^ (a + b - 1 - (α₁ + α₂)) := by
      rw [← Real.rpow_add hr]
      congr 1
    calc ((r ^ (a + b - 1) : ℝ) : ℂ) * (cornerDatum α₁ α₂ a D (r⁻¹ * τ) : ℂ) *
          (((r ^ (-(α₁ + α₂)) : ℝ) : ℂ) *
            (w - ((r⁻¹ * τ : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ))
        = (((r ^ (a + b - 1) : ℝ) : ℂ) * ((r ^ (-(α₁ + α₂)) : ℝ) : ℂ)) *
            ((cornerDatum α₁ α₂ a D (r⁻¹ * τ) : ℂ) *
              (w - ((r⁻¹ * τ : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) := by ring
      _ = ((r ^ (a + b - 1 - (α₁ + α₂)) : ℝ) : ℂ) *
            ((cornerDatum α₁ α₂ a D (r⁻¹ * τ) : ℂ) *
              (w - ((r⁻¹ * τ : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) := by
            rw [← Complex.ofReal_mul, hrpow]
  have hcomp_int : Integrable (fun τ : ℝ =>
      (cornerDatum α₁ α₂ a D (r⁻¹ * τ) : ℂ) *
        (w - ((r⁻¹ * τ : ℝ) : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) :=
    hw_int.comp_mul_left' hrinv.ne'
  refine ⟨(hcomp_int.const_mul _).congr (Eventually.of_forall fun τ => (hpt τ).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul]
  have hcv := Measure.integral_comp_inv_mul_left
    (fun x : ℝ => (cornerDatum α₁ α₂ a D x : ℂ) * (w - (x : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) r
  rw [hcv, abs_of_pos hr, Complex.real_smul, hw_eq]
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hzr_ne : z - (r : ℂ) ≠ 0 := sub_ofReal_ne_zero hz.ne' r
  have hw_pow1 : w ^ ((a - α₁ : ℝ) : ℂ) =
      ((r ^ (α₁ - a) : ℝ) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ) := by
    simp only [w]
    rw [ofReal_mul_cpow hrinv hz_ne, ← Complex.ofReal_cpow hrinv.le,
      Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
      show -(a - α₁) = α₁ - a from by ring]
  have hw_sub : w - 1 = ((r⁻¹ : ℝ) : ℂ) * (z - (r : ℂ)) := by
    simp only [w]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    rw [Complex.ofReal_inv]
    field_simp [hrC]
  have hw_pow2 : (w - 1) ^ ((-α₂ : ℝ) : ℂ) =
      ((r ^ α₂ : ℝ) : ℂ) * (z - (r : ℂ)) ^ ((-α₂ : ℝ) : ℂ) := by
    rw [hw_sub, ofReal_mul_cpow hrinv hzr_ne, ← Complex.ofReal_cpow hrinv.le,
      Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg]
  rw [hw_pow1, hw_pow2]
  have hr_all : r ^ (a + b - 1 - (α₁ + α₂)) * r * r ^ (α₁ - a) * r ^ α₂ = r ^ b := by
    nth_rewrite 2 [show r = r ^ (1 : ℝ) from (Real.rpow_one r).symm]
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  calc ((r ^ (a + b - 1 - (α₁ + α₂)) : ℝ) : ℂ) *
        ((r : ℂ) * ((eulerBeta a (α₁ - a) : ℂ) *
          (((r ^ (α₁ - a) : ℝ) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ)) *
          (((r ^ α₂ : ℝ) : ℂ) * (z - (r : ℂ)) ^ ((-α₂ : ℝ) : ℂ))))
      = (eulerBeta a (α₁ - a) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ) *
          ((((r ^ (a + b - 1 - (α₁ + α₂)) * r * r ^ (α₁ - a) * r ^ α₂ : ℝ)) : ℂ)) *
          (z - (r : ℂ)) ^ ((-α₂ : ℝ) : ℂ) := by push_cast; ring
    _ = (eulerBeta a (α₁ - a) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ) *
          ((r ^ b : ℝ) : ℂ) * (z - (r : ℂ)) ^ ((-α₂ : ℝ) : ℂ) := by rw [hr_all]

/-- The bi-infinite lacunary right measure `μ₂ = ∑_{k ∈ ℤ} λ₀^{kb} δ_{λ₀^k}`. -/
noncomputable def lacunaryRightMeasure (l₀ b : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℤ =>
    ENNReal.ofReal (l₀ ^ ((k : ℝ) * b)) • Measure.dirac (l₀ ^ (k : ℝ))

private lemma summable_lacunaryRight_weight {l₀ b α₂ : ℝ} (hl₀ : 1 < l₀)
    (hb0 : 0 < b) (hbα : b < α₂) :
    Summable fun k : ℤ => l₀ ^ ((k : ℝ) * b) * weight α₂ (l₀ ^ (k : ℝ)) := by
  have hl₀0 : 0 < l₀ := by linarith
  have hα₂0 : 0 < α₂ := lt_trans hb0 hbα
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · have hr0 : 0 ≤ l₀ ^ (b - α₂) := Real.rpow_nonneg hl₀0.le _
    have hr1 : l₀ ^ (b - α₂) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (Real.rpow_nonneg hl₀0.le _) (weight_nonneg _ _))
      (fun n => ?_) (summable_geometric_of_lt_one hr0 hr1)
    have hpos : 0 < l₀ ^ (n : ℝ) := Real.rpow_pos_of_pos hl₀0 _
    have hw_le : weight α₂ (l₀ ^ (n : ℝ)) ≤ (l₀ ^ (n : ℝ)) ^ (-α₂) := by
      rw [weight, abs_of_pos hpos]
      exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
    calc l₀ ^ ((n : ℝ) * b) * weight α₂ (l₀ ^ (n : ℝ))
        ≤ l₀ ^ ((n : ℝ) * b) * (l₀ ^ (n : ℝ)) ^ (-α₂) :=
          mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg hl₀0.le _)
      _ = (l₀ ^ (b - α₂)) ^ n := by
          rw [← Real.rpow_mul hl₀0.le, ← Real.rpow_add hl₀0, ← Real.rpow_natCast,
            ← Real.rpow_mul hl₀0.le]
          congr 1; ring
  · have hr0 : 0 ≤ l₀ ^ (-b) := Real.rpow_nonneg hl₀0.le _
    have hr1 : l₀ ^ (-b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (Real.rpow_nonneg hl₀0.le _) (weight_nonneg _ _))
      (fun n => ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left (l₀ ^ (-b)))
    have hcast : ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n : ℝ) + 1) := by push_cast; ring
    have hw1 : weight α₂ (l₀ ^ ((-((n : ℤ) + 1) : ℤ) : ℝ)) ≤ 1 := weight_le_one hα₂0.le _
    calc l₀ ^ (((-((n : ℤ) + 1) : ℤ) : ℝ) * b) *
          weight α₂ (l₀ ^ ((-((n : ℤ) + 1) : ℤ) : ℝ))
        ≤ l₀ ^ (((-((n : ℤ) + 1) : ℤ) : ℝ) * b) * 1 :=
          mul_le_mul_of_nonneg_left hw1 (Real.rpow_nonneg hl₀0.le _)
      _ = l₀ ^ (-b) * (l₀ ^ (-b)) ^ n := by
          rw [mul_one, hcast, show -((n : ℝ) + 1) * b = (-b) + (-b) * (n : ℝ) from by ring,
            Real.rpow_add hl₀0, Real.rpow_mul hl₀0.le, Real.rpow_natCast]

theorem memM_lacunaryRightMeasure {l₀ b α₂ : ℝ} (hl₀ : 1 < l₀)
    (hb0 : 0 < b) (hbα : b < α₂) :
    MemM α₂ (lacunaryRightMeasure l₀ b) := by
  have hl₀0 : 0 < l₀ := by linarith
  rw [MemM, lacunaryRightMeasure]
  refine integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) ?_
  refine (summable_lacunaryRight_weight hl₀ hb0 hbα).congr fun k => ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hl₀0.le _),
    Real.norm_of_nonneg (weight_nonneg _ _)]

theorem cauchyStieltjes_lacunaryRightMeasure {l₀ b α₂ : ℝ} (hl₀ : 1 < l₀)
    {z : ℂ} (_hz : z.im ≠ 0) :
    cauchyStieltjes α₂ (lacunaryRightMeasure l₀ b) z
      = ∑' k : ℤ, ((l₀ ^ ((k : ℝ) * b) : ℝ) : ℂ) *
          (z - ((l₀ ^ (k : ℝ) : ℝ) : ℂ)) ^ ((-α₂ : ℝ) : ℂ) := by
  have hl₀0 : 0 < l₀ := by linarith
  rw [cauchyStieltjes, lacunaryRightMeasure,
    integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  refine tsum_congr fun k => ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hl₀0.le _), Complex.real_smul]

/-- **Unconditional existence of the corner witness on every corner triangle.** -/
theorem cornerWitness_of_corner {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ < 1) :
    CornerWitness (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂) := by
  set α₁ : ℝ := 2 * (m₁ : ℝ) - δ₁
  set α₂ : ℝ := 2 * (m₂ : ℝ) - δ₂
  set D : ℕ := 2 * m₁ + 2 * m₂ - 2
  have hm₁R : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
  have hm₂R : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
  have hDR : (D : ℝ) = 2 * (m₁ : ℝ) + 2 * (m₂ : ℝ) - 2 := corner_degree_cast hm₁ hm₂
  have hDR0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have h₁ : 1 < α₁ := by simp only [α₁]; linarith
  have h₂ : 1 < α₂ := by simp only [α₂]; linarith
  have hDN : (D : ℝ) + 1 < α₁ + α₂ := by simp only [α₁, α₂, hDR]; linarith
  have hND2 : α₁ + α₂ < (D : ℝ) + 2 := by simp only [α₁, α₂, hDR]; linarith
  have hceil : ((⌈α₁ + α₂ - 1⌉ : ℤ) : ℝ) = (D : ℝ) + 1 := by
    have hce : ⌈α₁ + α₂ - 1⌉ = (D : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      refine ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hce]
    push_cast
    rfl
  -- Choose one fixed `a < α₁` close enough to `α₁` so `G_a(1) < 0` and `D + 1 - α₂ < a`
  have hev_neg := eventually_cornerDatum_one_neg hm₁ hm₂ hδ₁ hδ₂ hδ
  change {a : ℝ | cornerDatum α₁ α₂ a D 1 < 0} ∈ nhdsWithin α₁ (Iio α₁) at hev_neg
  obtain ⟨U, hU_open, hαU, hU_sub⟩ := mem_nhdsWithin.1 hev_neg
  obtain ⟨ε, hε0, hballU⟩ := Metric.isOpen_iff.1 hU_open α₁ hαU
  set alo : ℝ := max 0 ((D : ℝ) + 1 - α₂)
  have halo_lt : alo < α₁ := max_lt (by linarith) (by linarith)
  set a : ℝ := max ((alo + α₁) / 2) (α₁ - ε / 2)
  have ha_lt : a < α₁ := max_lt (by linarith) (by linarith)
  have halo_a : alo < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) halo_a
  have hDa : (D : ℝ) < a + α₂ - 1 := by
    have : (D : ℝ) + 1 - α₂ < a := lt_of_le_of_lt (le_max_right _ _) halo_a
    linarith
  have haD1 : a + α₂ - 1 < (D : ℝ) + 1 := by linarith
  have haD : a - 1 ≤ (D : ℝ) := by simp only [α₁] at ha_lt; linarith
  have ha_ball : a ∈ Metric.ball α₁ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    have : α₁ - ε / 2 ≤ a := le_max_right _ _
    linarith
  have hGa1_neg : cornerDatum α₁ α₂ a D 1 < 0 :=
    hU_sub ⟨hballU ha_ball, ha_lt⟩
  -- Choose one fixed `b ∈ (0, α₂)` in the admissible window `D + 1 < a + b < α₁ + α₂`
  set blo : ℝ := max 0 ((D : ℝ) + 1 - a)
  have hblo_lt : blo < α₂ := max_lt (by linarith) (by linarith)
  set b : ℝ := (blo + α₂) / 2
  have hb0 : 0 < b :=
    lt_of_le_of_lt (le_max_left 0 ((D : ℝ) + 1 - a)) (by simp only [b]; linarith)
  have hbα : b < α₂ := by simp only [b]; linarith
  have hDab : (D : ℝ) + 1 < a + b := by
    have : (D : ℝ) + 1 - a < b :=
      lt_of_le_of_lt (le_max_right 0 ((D : ℝ) + 1 - a)) (by simp only [b]; linarith)
    linarith
  have habN : a + b < α₁ + α₂ := by linarith
  -- Obtain uniform tail constant `C` for this single fixed `G_a`
  set G : ℝ → ℝ := cornerDatum α₁ α₂ a D
  set θ : ℝ := a + α₂ - 1
  set κ : ℝ := a + b
  have hdg_lt : (D : ℝ) < κ - 1 := by simp only [κ]; linarith
  have hθ_gt : κ - 1 < θ := by simp only [κ, θ]; linarith
  obtain ⟨Cs, hCs0, hCs⟩ := exists_abs_cornerDatum_small h₁ h₂ ha0 ha_lt hDa haD1
  obtain ⟨Cl, hCl0, hCl⟩ := exists_abs_cornerDatum_large h₁ h₂ ha0 ha_lt haD
  set C : ℝ := Cs + Cl
  have hC0 : 0 ≤ C := add_nonneg hCs0 hCl0
  have hsmall : ∀ x : ℝ, |x| ≤ 1 → |G x| ≤ C * |x| ^ θ := fun x hx =>
    (hCs x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCl0)
      (Real.rpow_nonneg (abs_nonneg x) _))
  have hlarge : ∀ x : ℝ, 1 ≤ |x| → |G x| ≤ C * |x| ^ (D : ℝ) := fun x hx =>
    (hCl x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCs0)
      (Real.rpow_nonneg (abs_nonneg x) _))
  have hG_cont : Continuous G := continuous_cornerDatum h₁ h₂ ha0 ha_lt D
  have hG0 : G 0 = 0 := cornerDatum_zero (by linarith) (by linarith) ha_lt
    (lt_of_le_of_lt hDR0 hDa) D
  -- Pick `l₀ > 1` large enough that `f 1 < 0`
  obtain ⟨l₀, hl₀, hf1_neg⟩ :=
    exists_lacunarySum_one_neg hC0 hGa1_neg hsmall hlarge hdg_lt hθ_gt
  have hl₀0 : 0 < l₀ := by linarith
  set f : ℝ → ℝ := lacunarySum l₀ κ G
  have hf_cont : Continuous f :=
    continuous_lacunarySum hl₀ hC0 hG_cont hG0 hsmall hlarge hDR0 hdg_lt hθ_gt
  obtain ⟨M₀, hM₀0, hbd_sum_abs, hbd_f⟩ :=
    exists_lacunarySum_abs_le_homogeneous hl₀ hC0 hG0 hsmall hlarge hDR0 hdg_lt hθ_gt
  have hκ0 : 0 < κ := by simp only [κ]; linarith
  have hf_int : Integrable (fun τ : ℝ => |f τ| * weight (α₁ + α₂) τ) :=
    integrable_abs_mul_weight_of_homogeneous_bound hκ0 habN hf_cont.measurable hbd_f
  set μ₁ : Measure ℝ := powerMeasure a 1 0
  set μ₂ : Measure ℝ := lacunaryRightMeasure l₀ b
  have hμ₁ : MemM α₁ μ₁ := memM_powerMeasure ha0 ha_lt zero_le_one le_rfl
  have hμ₂ : MemM α₂ μ₂ := memM_lacunaryRightMeasure hl₀ hb0 hbα
  -- Transform identity on the open upper half plane
  have hrep_upper : ∀ z : ℂ, 0 < z.im →
      cauchyStieltjes α₁ μ₁ z * cauchyStieltjes α₂ μ₂ z
        = ∫ τ : ℝ, (f τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ) := by
    intro z hz
    have hN0 : 0 < α₁ + α₂ := by linarith
    set H : ℤ → ℝ → ℂ := fun k τ =>
      (((l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * τ) : ℝ)) : ℂ) *
        (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
    have hpt_tsum : ∀ τ : ℝ,
        (f τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ) = ∑' k : ℤ, H k τ := by
      intro τ
      have hsum_τ := summable_lacunary_everywhere hl₀ hG0 hsmall hlarge hdg_lt hθ_gt τ
      have hofR : (f τ : ℂ) =
          ∑' k : ℤ, (((l₀ ^ ((k : ℝ) * (κ - 1)) * G (l₀ ^ (-(k : ℝ)) * τ) : ℝ)) : ℂ) :=
        Complex.ofRealCLM.map_tsum hsum_τ
      rw [hofR, ← tsum_mul_right]
    have hH_meas : ∀ k : ℤ, AEStronglyMeasurable (H k) volume := fun k =>
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (hG_cont.comp (continuous_const.mul continuous_id)))).mul
        (continuous_cpow_sub hz.ne' _)).aestronglyMeasurable
    have hH_fin : (∑' k : ℤ, ∫⁻ τ : ℝ, ‖H k τ‖ₑ) ≠ ⊤ := by
      rw [← lintegral_tsum fun k => (hH_meas k).eNorm]
      have hdom_int : Integrable
          (fun τ : ℝ => (kappa z ^ (α₁ + α₂) * M₀) * (|τ| ^ (κ - 1) * weight (α₁ + α₂) τ)) :=
        (integrable_abs_rpow_mul_weight hκ0 habN).const_mul _
      have hdom_fin :
          ∫⁻ τ : ℝ, ENNReal.ofReal
            ((kappa z ^ (α₁ + α₂) * M₀) * (|τ| ^ (κ - 1) * weight (α₁ + α₂) τ)) < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun τ =>
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (kappa_pos z).le _) hM₀0)
            (mul_nonneg (Real.rpow_nonneg (abs_nonneg τ) _) (weight_nonneg _ τ)))).1 hdom_int.2
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun τ => ?_) hdom_fin)
      have hsum_abs_τ := summable_lacunary_everywhere hl₀
        (G := fun x => |G x|) (by rw [hG0, abs_zero])
        (fun x hx => by rw [abs_abs]; exact hsmall x hx)
        (fun x hx => by rw [abs_abs]; exact hlarge x hx) hdg_lt hθ_gt τ
      have hsum_norm_τ : Summable (fun k : ℤ => ‖H k τ‖) := by
        refine (hsum_abs_τ.mul_right ‖(z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)‖).congr fun k => ?_
        simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_mul]
        rw [abs_of_pos (Real.rpow_pos_of_pos hl₀0 _)]
      have htsum_eq : (∑' k : ℤ, ‖H k τ‖ₑ) = ENNReal.ofReal (∑' k : ℤ, ‖H k τ‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg _) hsum_norm_τ]
        refine tsum_congr fun k => ?_
        rw [← ofReal_norm]
      rw [htsum_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hval : (∑' k : ℤ, ‖H k τ‖)
          = lacunarySum l₀ κ (fun x => |G x|) τ *
              ‖(z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)‖ := by
        unfold lacunarySum
        rw [← tsum_mul_right]
        refine tsum_congr fun k => ?_
        simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_mul]
        rw [abs_of_pos (Real.rpow_pos_of_pos hl₀0 _)]
      rw [hval]
      calc lacunarySum l₀ κ (fun x => |G x|) τ *
            ‖(z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)‖
          ≤ (M₀ * |τ| ^ (κ - 1)) * (kappa z ^ (α₁ + α₂) * weight (α₁ + α₂) τ) :=
            mul_le_mul (hbd_sum_abs τ) (norm_cpow_sub_le hN0.le hz.ne' τ)
              (norm_nonneg _) (mul_nonneg hM₀0 (Real.rpow_nonneg (abs_nonneg τ) _))
        _ = (kappa z ^ (α₁ + α₂) * M₀) * (|τ| ^ (κ - 1) * weight (α₁ + α₂) τ) := by ring
    rw [integral_congr_ae (Eventually.of_forall hpt_tsum), integral_tsum hH_meas hH_fin]
    have hterm_eq : ∀ k : ℤ,
        (∫ τ : ℝ, H k τ)
          = ((eulerBeta a (α₁ - a) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ)) *
              (((l₀ ^ ((k : ℝ) * b) : ℝ) : ℂ) *
                (z - ((l₀ ^ (k : ℝ) : ℝ) : ℂ)) ^ ((-α₂ : ℝ) : ℂ)) := by
      intro k
      set r : ℝ := l₀ ^ (k : ℝ)
      have hr : 0 < r := Real.rpow_pos_of_pos hl₀0 _
      have hH_rw : H k = fun τ : ℝ =>
          ((r ^ (a + b - 1) * cornerDatum α₁ α₂ a D (r⁻¹ * τ) : ℝ) : ℂ) *
            (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ) := by
        funext τ
        simp only [H, G, κ, r]
        rw [← Real.rpow_mul hl₀0.le, ← Real.rpow_neg hl₀0.le]
      rw [hH_rw,
        (integrable_and_integral_rescaled_cornerDatum_cpow_sub h₁ h₂ ha0 ha_lt hr hDN hz).2]
      have hrb : r ^ b = l₀ ^ ((k : ℝ) * b) := (Real.rpow_mul hl₀0.le _ _).symm
      rw [hrb]
      ring
    rw [tsum_congr hterm_eq, tsum_mul_left]
    have hCS1 : cauchyStieltjes α₁ μ₁ z =
        (eulerBeta a (α₁ - a) : ℂ) * z ^ ((a - α₁ : ℝ) : ℂ) := by
      simp only [μ₁]
      rw [cauchyStieltjes_powerMeasure ha0 ha_lt zero_le_one le_rfl hz]
      simp
    have hCS2 : cauchyStieltjes α₂ μ₂ z =
        ∑' k : ℤ, ((l₀ ^ ((k : ℝ) * b) : ℝ) : ℂ) *
          (z - ((l₀ ^ (k : ℝ) : ℝ) : ℂ)) ^ ((-α₂ : ℝ) : ℂ) :=
      cauchyStieltjes_lacunaryRightMeasure hl₀ hz.ne'
    rw [hCS1, hCS2]
  -- Assemble all requirements of `CornerWitness α₁ α₂`
  refine ⟨a, b, l₀, μ₁, μ₂, f, ha0, ha_lt, hb0, hbα, hl₀, ?_, hμ₁, hμ₂,
    hf_cont.measurable, hf_cont.continuousOn, ?_, hf1_neg, hf_int, ?_⟩
  · rw [hceil]; exact hDab
  · intro τ _
    exact lacunarySum_homogeneous hl₀ G τ
  · intro z hz
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · set z' : ℂ := (starRingEnd ℂ) z
      have hz' : 0 < z'.im := by simp [z', hneg]
      have hup := hrep_upper z' hz'
      have hLHS : cauchyStieltjes α₁ μ₁ z * cauchyStieltjes α₂ μ₂ z =
          (starRingEnd ℂ) (cauchyStieltjes α₁ μ₁ z' * cauchyStieltjes α₂ μ₂ z') := by
        rw [map_mul]
        simp only [z', cauchyStieltjes_conj α₁ μ₁ hz, cauchyStieltjes_conj α₂ μ₂ hz]
        simp
      have hRHS : (starRingEnd ℂ)
          (∫ τ : ℝ, (f τ : ℂ) * (z' - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ))
          = ∫ τ : ℝ, (f τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ) := by
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        dsimp only
        have him' : (z' - (τ : ℂ)).im ≠ 0 := by simpa using hz'.ne'
        rw [map_mul, Complex.conj_ofReal, conj_cpow_of_im_ne_zero him', map_sub,
          Complex.conj_ofReal]
        simp [z']
      rw [hLHS, hup, hRHS]
    · exact hrep_upper z hpos

end TransformIdentityAndCornerWitness

end CauchyStieltjesUniversalPairs.CornerWitnessConstruction
