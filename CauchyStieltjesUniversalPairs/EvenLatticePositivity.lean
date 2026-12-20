/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.BetaKernel
import CauchyStieltjesUniversalPairs.PositivityBelowOne

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Positivity of the product on the even lattice, through the exterior kernel

With `M⁺_α(ℝ)` and `C_α[μ]` as in `PositivityBelowOne`, this module proves the second positive
half of the characterisation of universal exponent pairs: for orders `α₁ = p+1` and `α₂ = q+1`
with `p, q` odd — that is, for a pair of **positive even integers** — and for every pair of
measures `μ₁ ∈ M⁺_{α₁}(ℝ)`, `μ₂ ∈ M⁺_{α₂}(ℝ)` there is `ν ∈ M⁺_{α₁+α₂}(ℝ)` with
`C_{α₁}[μ₁] C_{α₂}[μ₂] = C_{α₁+α₂}[ν]`.

## Why the even lattice, and only the even lattice

The Euler kernel of `BetaKernel`,
`k_{s,t}(τ) = B(α₁,α₂)^{-1} (τ-s)^{α₂-1}(t-τ)^{α₁-1}(t-s)^{1-N}` on `(s,t)`, is a probability
density for all `α₁, α₂ > 0`, but the superposition `∬ k_{s,t} dμ₁ dμ₂` can have infinite mass on
compact sets once `N > 1` (two atoms at `∓R` spread a unit of mass over an interval of length
`2R`, which is `R^{N-1}` too much).  What rescues the even lattice is a different representation.

At integer orders the function `q_{s,t}(τ) = B(α₁,α₂)^{-1}(τ-s)^{α₂-1}(t-τ)^{α₁-1}(t-s)^{1-N}`
is a *polynomial in `τ` of degree exactly `N-2`*, and polynomials of degree `≤ N-2` lie in the
kernel of `C_N` (`integral_polynomial_mul_inv_pow_eq_zero`).  Hence the **exterior kernel**

```
k̃_{s,t} = k_{s,t} - q_{s,t} = -q_{s,t} · 1_{ℝ ∖ (s,t)}
```

represents the same product, `∫ k̃_{s,t}(τ)(z-τ)^{-N} dτ = (z-s)^{-α₁}(z-t)^{-α₂}`
(`integrable_and_integral_exteriorKernel`), and it is supported *outside* `[s,t]`, where it decays
against `|z-τ|^{-N}` like `τ^{-2}`.  Its sign is the whole secret:

```
k̃_{s,t} ≥ 0 everywhere  ⟺  α₁ and α₂ are both even
```

(`exteriorKernel_nonneg_iff_even_even`): for `τ > t` the sign of `k̃` is `-(-1)^{α₁-1}` and for
`τ < s` it is `-(-1)^{α₂-1}`, so both branches are nonnegative exactly when both orders are even.
This is the structural reason the even lattice survives, and it is why the pairs with one order
even and the other not are *not* reachable this way.

## The hybrid measure

The exterior kernel is **not** a uniform substitute for the interior one.  Its weighted mass
`∫ k̃_{s,t}(τ)(1+|τ|)^{-N} dτ` is *not* bounded by `C (1+|s|)^{-α₁}(1+|t|)^{-α₂}` uniformly in
`s < t`: at `α₁ = α₂ = 2`, `s = R`, `t = R+1` one has `k̃(τ) = 6 (τ-R)(τ-R-1)` on `(R+1,∞)`, so
the mass is of order `R^{-1}`, while the required bound is of order `R^{-4}`.  (Letting `t ↓ s`
at fixed `s` makes it worse still, the mass blowing up like `(t-s)^{-(N-1)}`.)  Conversely the
interior kernel has mass at most `1` always, and satisfies the required bound precisely when the
two points are *not* on opposite sides of a fixed interval.

The representing measure is therefore a **hybrid**: the interior (Euler) superposition over the
region `feynmanRegion = {(s,t) : (-1 ≤ s ∧ -1 ≤ t) ∨ (s ≤ 1 ∧ t ≤ 1)}`, plus the two exterior
rays over its complement `{s < -1 < 1 < t} ∪ {t < -1 < 1 < s}`.  Both pieces represent the same
product, so any measurable choice between them represents the product; the split is made so that
both weighted-mass bounds hold.

## Declarations carried over from the earlier Bernstein–Cauchy–Stieltjes development

All of the following are carried over from `bernstein-cauchy-stieltjes-lean`
(namespace prefix `OperatorTheoryNotes.`), re-typed in the `(z - τ)^{-α}` sign convention used
here (the earlier development uses `(z + τ)^{-α}`, so every statement is the image of the earlier
one under `τ ↦ -τ`), with new names and docstrings:

| here | there |
| --- | --- |
| `norm_sub_ofReal_sq` | `CauchyProductEvenLattice.norm_add_ofReal_sq` |
| `im_le_norm_sub_ofReal` | `CauchyProductEvenLattice.im_le_norm_add_ofReal` |
| `integrable_inv_norm_sq` | `CauchyProductEvenLattice.integrable_inv_norm_sq` |
| `continuous_inv_pow_sub` | `CauchyProductEvenLattice.continuous_inv_pow` |
| `integrable_inv_pow_sub` | `CauchyProductEvenLattice.integrable_inv_pow` |
| `tendsto_inv_sub_ofReal_atTop/atBot` | `CauchyProductEvenLattice.tendsto_inv_add_ofReal_atTop/atBot` |
| `hasDerivAt_inv_sub_pow` | `CauchyProductAllEvenCorners.hasDerivAt_inv_add_pow` |
| `integral_inv_sub_pow_eq_zero` | `CauchyProductAllEvenCorners.integral_inv_add_pow_eq_zero` |
| `pow_mul_inv_pow_expand` | `CauchyProductAllEvenCorners.pow_mul_inv_pow_expand` |
| `integrable_and_integral_pow_mul_inv_pow` | `CauchyProductAllEvenCorners.integrable_and_integral_pow_mul_inv_pow` |
| `integral_polynomial_mul_inv_pow_eq_zero` | `CauchyProductAllEvenCorners.integral_polynomial_mul_inv_pow_eq_zero` |
| `betaConst`, `betaConst_pos` | `CauchyProductAllEvenCorners.betaConst`, `.betaConst_pos` |
| `feynmanRegion`, `measurableSet_feynmanRegion`, `mem_compl_feynmanRegion` | `CauchyProductEvenLattice.feynmanRegion`, `.measurableSet_feynmanRegion`, `.mem_compl_feynmanRegion` |
| `rayDensity`, `rayDensity_nonneg` | `CauchyProductAllEvenCorners.rayDensity`, `.rayDensity_nonneg` |
| `outer_aux_integral` | `CauchyProductAllEvenCorners.outer_aux_integral` |

The sign lemmas `CauchyProductPositivity.kernel_nonneg_of_even` and `.kernel_nonpos_of_odd` of
that development are *not* reused: their names are stated in terms of the orders while their
hypotheses are stated in terms of the exponents `α - 1`, which inverts the parity, and they
concern only the bare monomial product; `exteriorKernel_nonneg_iff_even_even` below is proved
from scratch as an equivalence for the normalised kernel.  The Feynman-primitive block
(`feynPrim`, `ray_right`, `ray_left`, `outer_param`) is also *not* reused: the exterior
representation is obtained here from the polynomial-kernel lemma together with the Euler
identity of `PositivityBelowOne`, which is shorter.
-/

namespace CauchyStieltjesUniversalPairs.EvenLatticePositivity

open Real MeasureTheory Set Filter Topology

open CauchyStieltjesUniversalPairs.BetaKernel

open CauchyStieltjesUniversalPairs.PositivityBelowOne

/-! ## Integer powers of `z - τ` -/

section Powers

variable {z : ℂ}

/-- The real exponent `-(n : ℝ)` of a nonzero complex number is the inverse of the `n`-th power. -/
lemma cpow_neg_natCast {w : ℂ} (n : ℕ) : w ^ ((-(n : ℝ) : ℝ) : ℂ) = (w ^ n)⁻¹ := by
  rw [show (((-(n : ℝ) : ℝ)) : ℂ) = -((n : ℕ) : ℂ) by push_cast; ring, Complex.cpow_neg,
    Complex.cpow_natCast]

/-- The generalised Cauchy–Stieltjes transform at a natural order is the integer-power one. -/
lemma cauchyStieltjes_natCast (n : ℕ) (μ : Measure ℝ) (z : ℂ) :
    cauchyStieltjes (n : ℝ) μ z = ∫ τ : ℝ, ((z - (τ : ℂ)) ^ n)⁻¹ ∂μ := by
  rw [cauchyStieltjes]
  exact integral_congr_ae (Eventually.of_forall fun τ => cpow_neg_natCast n)

lemma norm_sub_ofReal_sq (τ : ℝ) : ‖z - (τ : ℂ)‖ ^ 2 = (τ - z.re) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma im_le_norm_sub_ofReal (τ : ℝ) : z.im ≤ ‖z - (τ : ℂ)‖ := by
  have h := Complex.abs_im_le_norm (z - (τ : ℂ))
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
  exact (le_abs_self _).trans h

lemma integrable_inv_norm_sq (hz : 0 < z.im) :
    Integrable (fun τ : ℝ => (‖z - (τ : ℂ)‖ ^ 2)⁻¹) := by
  have h := (ProbabilityTheory.integrable_cauchyPDFReal z.re (γ := z.im.toNNReal)).const_mul
    (π / z.im)
  refine h.congr (Eventually.of_forall fun τ => ?_)
  dsimp only
  simp only [ProbabilityTheory.cauchyPDFReal, Real.coe_toNNReal _ hz.le, norm_sub_ofReal_sq]
  have hπ := Real.pi_pos
  have hy := hz.ne'
  field_simp

lemma continuous_inv_pow_sub (hz : 0 < z.im) (k : ℕ) :
    Continuous (fun τ : ℝ => (z - (τ : ℂ))⁻¹ ^ k) :=
  ((continuous_const.sub Complex.continuous_ofReal).inv₀
    (fun τ => sub_ofReal_ne_zero hz.ne' τ)).pow k

lemma integrable_inv_pow_sub (hz : 0 < z.im) {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun τ : ℝ => (z - (τ : ℂ))⁻¹ ^ k) := by
  refine Integrable.mono' ((integrable_inv_norm_sq hz).const_mul (z.im ^ (k - 2))⁻¹)
    (continuous_inv_pow_sub hz k).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  have hu := im_le_norm_sub_ofReal (z := z) τ
  have hy : 0 < z.im ^ (k - 2) := pow_pos hz _
  have hn : 0 < ‖z - (τ : ℂ)‖ := hz.trans_le hu
  rw [norm_pow, norm_inv, inv_pow, ← mul_inv]
  apply inv_anti₀ (by positivity)
  calc z.im ^ (k - 2) * ‖z - (τ : ℂ)‖ ^ 2 ≤ ‖z - (τ : ℂ)‖ ^ (k - 2) * ‖z - (τ : ℂ)‖ ^ 2 := by
        gcongr
    _ = ‖z - (τ : ℂ)‖ ^ k := by rw [← pow_add]; congr 1; omega

lemma tendsto_inv_sub_ofReal_atTop :
    Tendsto (fun τ : ℝ => (z - (τ : ℂ))⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
  refine tendsto_atTop_mono (fun τ => ?_) (tendsto_atTop_add_const_left _ (-z.re) tendsto_id)
  have h := Complex.abs_re_le_norm (z - (τ : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  have h2 := neg_le_abs (z.re - τ)
  simp only [id_eq]
  linarith

lemma tendsto_inv_sub_ofReal_atBot :
    Tendsto (fun τ : ℝ => (z - (τ : ℂ))⁻¹) atBot (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
  refine tendsto_atTop_mono (fun τ => ?_)
    (tendsto_atTop_add_const_left _ z.re tendsto_neg_atBot_atTop)
  have h := Complex.abs_re_le_norm (z - (τ : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  linarith [le_abs_self (z.re - τ)]

end Powers

/-! ## Polynomial densities of degree `≤ N - 2` lie in the kernel of `C_N` -/

section PolyKernel

variable {z : ℂ}

lemma hasDerivAt_inv_sub_pow (hz : 0 < z.im) (j : ℕ) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => (((j : ℂ) + 1)⁻¹) * (z - (r : ℂ))⁻¹ ^ (j + 1))
      ((z - (τ : ℂ))⁻¹ ^ (j + 2)) τ := by
  have hne := sub_ofReal_ne_zero hz.ne' τ
  have hg : HasDerivAt (fun w : ℂ => (z - w)⁻¹) ((z - (τ : ℂ))⁻¹ ^ 2) (τ : ℂ) := by
    have h2 := (hasDerivAt_inv hne).comp (τ : ℂ) ((hasDerivAt_id (τ : ℂ)).const_sub z)
    simpa [Function.comp_def, inv_pow] using h2
  have h3 := ((hg.pow (j + 1)).const_mul (((j : ℂ) + 1)⁻¹)).comp_ofReal
  convert h3 using 1
  have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  simp only [Nat.add_sub_cancel]
  push_cast
  generalize (z - (τ : ℂ))⁻¹ = X
  field_simp
  ring

/-- `∫_ℝ (z-τ)^{-k} dτ = 0` for `k ≥ 2`, `Im z > 0`. -/
lemma integral_inv_sub_pow_eq_zero (hz : 0 < z.im) {k : ℕ} (hk : 2 ≤ k) :
    ∫ τ : ℝ, (z - (τ : ℂ))⁻¹ ^ k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hl : ∀ {l : Filter ℝ}, Tendsto (fun τ : ℝ => (z - (τ : ℂ))⁻¹) l (𝓝 0) →
      Tendsto (fun τ : ℝ => (((j : ℂ) + 1)⁻¹) * (z - (τ : ℂ))⁻¹ ^ (j + 1)) l (𝓝 0) := by
    intro l h
    have := (h.pow (j + 1)).const_mul (((j : ℂ) + 1)⁻¹)
    simpa using this
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_inv_sub_pow hz j)
    (integrable_inv_pow_sub hz hk) (hl tendsto_inv_sub_ofReal_atBot)
    (hl tendsto_inv_sub_ofReal_atTop), sub_self]

lemma pow_mul_inv_pow_expand (hz : 0 < z.im) {j N : ℕ} (hj : j ≤ N) (τ : ℝ) :
    (τ : ℂ) ^ j * ((z - (τ : ℂ)) ^ N)⁻¹ = ∑ i ∈ Finset.range (j + 1),
      z ^ (j - i) * (-1 : ℂ) ^ i * (j.choose i : ℂ) * (z - (τ : ℂ))⁻¹ ^ (N - i) := by
  have hne := sub_ofReal_ne_zero hz.ne' τ
  have h1 : (τ : ℂ) ^ j = ∑ i ∈ Finset.range (j + 1),
      ((z - (τ : ℂ)) * (-1 : ℂ)) ^ i * z ^ (j - i) * (j.choose i : ℂ) := by
    rw [← add_pow]
    ring_nf
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hj
  have e : ((z - (τ : ℂ)) ^ N)⁻¹ = (z - (τ : ℂ))⁻¹ ^ (N - i) * (z - (τ : ℂ))⁻¹ ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi', inv_pow]
  rw [e, mul_pow, inv_pow (z - (τ : ℂ)) i]
  field_simp

/-- **Kernel of `C_N` on monomials.**  `∫_ℝ τ^j (z-τ)^{-N} dτ = 0` for `j + 2 ≤ N`, `Im z > 0`,
the integral being absolutely convergent. -/
lemma integrable_and_integral_pow_mul_inv_pow (hz : 0 < z.im) {j N : ℕ} (hj : j + 2 ≤ N) :
    Integrable (fun τ : ℝ => (τ : ℂ) ^ j * ((z - (τ : ℂ)) ^ N)⁻¹) ∧
      ∫ τ : ℝ, (τ : ℂ) ^ j * ((z - (τ : ℂ)) ^ N)⁻¹ = 0 := by
  have hfun : (fun τ : ℝ => (τ : ℂ) ^ j * ((z - (τ : ℂ)) ^ N)⁻¹) = fun τ : ℝ =>
      ∑ i ∈ Finset.range (j + 1), z ^ (j - i) * (-1 : ℂ) ^ i * (j.choose i : ℂ) *
        (z - (τ : ℂ))⁻¹ ^ (N - i) := by
    funext τ
    exact pow_mul_inv_pow_expand hz (by omega) τ
  have hint : ∀ i ∈ Finset.range (j + 1), Integrable (fun τ : ℝ =>
      z ^ (j - i) * (-1 : ℂ) ^ i * (j.choose i : ℂ) * (z - (τ : ℂ))⁻¹ ^ (N - i)) := by
    intro i hi
    have := Finset.mem_range.1 hi
    exact (integrable_inv_pow_sub hz (by omega)).const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [integral_const_mul, integral_inv_sub_pow_eq_zero hz (by omega), mul_zero]

/-- **Polynomial densities of degree `≤ N-2` lie in the kernel of `C_N`.**  For every complex
polynomial `P` with `deg P + 2 ≤ N` and `Im z > 0`, `∫_ℝ P(τ)(z-τ)^{-N} dτ = 0`, the integral
being absolutely convergent. -/
theorem integral_polynomial_mul_inv_pow_eq_zero (hz : 0 < z.im) (P : Polynomial ℂ) {N : ℕ}
    (hP : P.natDegree + 2 ≤ N) :
    Integrable (fun τ : ℝ => P.eval (τ : ℂ) * ((z - (τ : ℂ)) ^ N)⁻¹) ∧
      ∫ τ : ℝ, P.eval (τ : ℂ) * ((z - (τ : ℂ)) ^ N)⁻¹ = 0 := by
  have hfun : (fun τ : ℝ => P.eval (τ : ℂ) * ((z - (τ : ℂ)) ^ N)⁻¹) = fun τ : ℝ =>
      ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * ((τ : ℂ) ^ i * ((z - (τ : ℂ)) ^ N)⁻¹) := by
    funext τ
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint : ∀ i ∈ Finset.range (P.natDegree + 1), Integrable (fun τ : ℝ =>
      P.coeff i * ((τ : ℂ) ^ i * ((z - (τ : ℂ)) ^ N)⁻¹)) := by
    intro i hi
    have := Finset.mem_range.1 hi
    exact (integrable_and_integral_pow_mul_inv_pow hz (by omega)).1.const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [integral_const_mul, (integrable_and_integral_pow_mul_inv_pow hz (by omega)).2, mul_zero]

end PolyKernel

/-! ## The Beta normalisation at integer orders -/

/-- The Beta normalisation `c_{p,q} = (p+q+1)! / (p! q!)`, so that `c_{p,q} B(q+1,p+1) = 1`. -/
noncomputable def betaConst (p q : ℕ) : ℝ :=
  ((p + q + 1).factorial : ℝ) / (p.factorial * q.factorial)

lemma betaConst_pos (p q : ℕ) : 0 < betaConst p q := by
  unfold betaConst
  have h1 : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have h2 : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  have h3 : (0 : ℝ) < (p + q + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  positivity

/-- `B(q+1, p+1) = (betaConst p q)⁻¹`. -/
lemma eulerBeta_natCast (p q : ℕ) :
    eulerBeta ((q : ℝ) + 1) ((p : ℝ) + 1) = (betaConst p q)⁻¹ := by
  have h1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  rw [eulerBeta_eq_gamma_div h1 h2]
  have e1 : Real.Gamma ((q : ℝ) + 1) = (q.factorial : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial q
  have e2 : Real.Gamma ((p : ℝ) + 1) = (p.factorial : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial p
  have e3 : Real.Gamma ((q : ℝ) + 1 + ((p : ℝ) + 1)) = ((p + q + 1).factorial : ℝ) := by
    have : ((q : ℝ) + 1 + ((p : ℝ) + 1)) = ((p + q + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [this]
    simpa using Real.Gamma_nat_eq_factorial (p + q + 1)
  rw [e1, e2, e3, betaConst]
  have h3 : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have h4 : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  have h5 : (0 : ℝ) < (p + q + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-! ## The exterior kernel and its sign -/

/-- The polynomial `c_{p,q} (τ-s)^q (t-τ)^p (t-s)^{-(p+q+1)}`: on `(s,t)` this is the Euler
kernel at the orders `(α₁, α₂) = (p+1, q+1)`, and it is a polynomial in `τ` of degree `p + q`. -/
noncomputable def exteriorDensity (p q : ℕ) (s t τ : ℝ) : ℝ :=
  betaConst p q * ((τ - s) ^ q * (t - τ) ^ p) * ((t - s) ^ (p + q + 1))⁻¹

/-- **The exterior kernel** `k̃_{s,t} = k_{s,t} - q_{s,t} = -q_{s,t} · 1_{ℝ ∖ (s,t)}`: the
representing density supported outside the interval. -/
noncomputable def exteriorKernel (p q : ℕ) (s t τ : ℝ) : ℝ :=
  if τ ∈ Ioo s t then 0 else -exteriorDensity p q s t τ

lemma exteriorKernel_of_mem {p q : ℕ} {s t τ : ℝ} (h : τ ∈ Ioo s t) :
    exteriorKernel p q s t τ = 0 := by
  simp [exteriorKernel, h]

lemma exteriorKernel_of_notMem {p q : ℕ} {s t τ : ℝ} (h : τ ∉ Ioo s t) :
    exteriorKernel p q s t τ = -exteriorDensity p q s t τ := by
  simp [exteriorKernel, h]

lemma even_add_one_iff_odd (n : ℕ) : Even (n + 1) ↔ Odd n :=
  Nat.even_add_one.trans Nat.not_even_iff_odd

/-- **The structural reason the even lattice survives.**  The exterior kernel of the pair of
orders `(α₁, α₂) = (p+1, q+1)` is nonnegative on the whole line if and only if both orders are
even.  For `τ > t` the sign of `k̃` is `-(-1)^{α₁-1} = (-1)^{α₁}` and for `τ < s` it is
`-(-1)^{α₂-1} = (-1)^{α₂}`, so both branches are nonnegative exactly when `α₁` and `α₂` are
both even; and off the even lattice at least one branch is strictly negative. -/
theorem exteriorKernel_nonneg_iff_even_even (p q : ℕ) {s t : ℝ} (hst : s < t) :
    (∀ τ : ℝ, 0 ≤ exteriorKernel p q s t τ) ↔ (Even (p + 1) ∧ Even (q + 1)) := by
  have hd : (0 : ℝ) < t - s := by linarith
  have hc : 0 < betaConst p q := betaConst_pos p q
  have hinv : (0 : ℝ) < ((t - s) ^ (p + q + 1))⁻¹ := inv_pos.2 (pow_pos hd _)
  rw [even_add_one_iff_odd, even_add_one_iff_odd]
  constructor
  · intro h
    constructor
    · by_contra hp
      rw [Nat.not_odd_iff_even] at hp
      have hτ : (t + 1) ∉ Ioo s t := by
        rintro ⟨-, h2⟩
        linarith
      have hval := h (t + 1)
      rw [exteriorKernel_of_notMem hτ, exteriorDensity] at hval
      have e1 : (0 : ℝ) < (t + 1 - s) ^ q := pow_pos (by linarith) q
      have e2 : (t - (t + 1)) ^ p = 1 := by
        rw [show t - (t + 1) = (-1 : ℝ) by ring, hp.neg_one_pow]
      rw [e2, mul_one] at hval
      have hpos : 0 < betaConst p q * (t + 1 - s) ^ q * ((t - s) ^ (p + q + 1))⁻¹ :=
        mul_pos (mul_pos hc e1) hinv
      linarith
    · by_contra hq
      rw [Nat.not_odd_iff_even] at hq
      have hτ : (s - 1) ∉ Ioo s t := by
        rintro ⟨h1, -⟩
        linarith
      have hval := h (s - 1)
      rw [exteriorKernel_of_notMem hτ, exteriorDensity] at hval
      have e1 : (0 : ℝ) < (t - (s - 1)) ^ p := pow_pos (by linarith) p
      have e2 : (s - 1 - s) ^ q = 1 := by
        rw [show s - 1 - s = (-1 : ℝ) by ring, hq.neg_one_pow]
      rw [e2, one_mul] at hval
      have hpos : 0 < betaConst p q * (t - (s - 1)) ^ p * ((t - s) ^ (p + q + 1))⁻¹ :=
        mul_pos (mul_pos hc e1) hinv
      linarith
  · rintro ⟨hp, hq⟩ τ
    by_cases hτ : τ ∈ Ioo s t
    · rw [exteriorKernel_of_mem hτ]
    · rw [exteriorKernel_of_notMem hτ, exteriorDensity]
      have hcase : τ ≤ s ∨ t ≤ τ := by
        rcases le_or_gt τ s with h | h
        · exact Or.inl h
        · rcases le_or_gt t τ with h2 | h2
          · exact Or.inr h2
          · exact absurd (mem_Ioo.2 ⟨h, h2⟩) hτ
      have hprod : (τ - s) ^ q * (t - τ) ^ p ≤ 0 := by
        rcases hcase with h | h
        · have h1 : (τ - s) ^ q ≤ 0 := hq.pow_nonpos (by linarith)
          have h2 : 0 ≤ (t - τ) ^ p := pow_nonneg (by linarith) p
          nlinarith [mul_nonneg (neg_nonneg.2 h1) h2]
        · have h1 : 0 ≤ (τ - s) ^ q := pow_nonneg (by linarith) q
          have h2 : (t - τ) ^ p ≤ 0 := hp.pow_nonpos (by linarith)
          nlinarith [mul_nonneg h1 (neg_nonneg.2 h2)]
      have hnn : 0 ≤ betaConst p q * (-((τ - s) ^ q * (t - τ) ^ p)) *
          ((t - s) ^ (p + q + 1))⁻¹ :=
        mul_nonneg (mul_nonneg hc.le (by linarith)) hinv.le
      have hrw : -(betaConst p q * ((τ - s) ^ q * (t - τ) ^ p) * ((t - s) ^ (p + q + 1))⁻¹)
          = betaConst p q * (-((τ - s) ^ q * (t - τ) ^ p)) * ((t - s) ^ (p + q + 1))⁻¹ := by
        ring
      rw [hrw]
      exact hnn

/-! ## The exterior kernel represents the same product -/

/-- The exterior density as a complex polynomial in `τ`. -/
noncomputable def exteriorPoly (p q : ℕ) (s t : ℝ) : Polynomial ℂ :=
  Polynomial.C ((betaConst p q * ((t - s) ^ (p + q + 1))⁻¹ : ℝ) : ℂ) *
    (Polynomial.X - Polynomial.C ((s : ℝ) : ℂ)) ^ q *
    (Polynomial.C ((t : ℝ) : ℂ) - Polynomial.X) ^ p

lemma eval_exteriorPoly (p q : ℕ) (s t τ : ℝ) :
    (exteriorPoly p q s t).eval ((τ : ℝ) : ℂ) = ((exteriorDensity p q s t τ : ℝ) : ℂ) := by
  unfold exteriorPoly exteriorDensity
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X]
  push_cast
  ring

lemma natDegree_exteriorPoly_le (p q : ℕ) (s t : ℝ) :
    (exteriorPoly p q s t).natDegree ≤ p + q := by
  unfold exteriorPoly
  compute_degree
  omega

lemma exteriorDensity_segment {p q : ℕ} {s t : ℝ} (hst : s < t) (u : ℝ) :
    (t - s) * exteriorDensity p q s t (s + u * (t - s)) = betaConst p q * (u ^ q * (1 - u) ^ p) := by
  have hd : (t - s) ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; linarith [h]
  unfold exteriorDensity
  rw [show s + u * (t - s) - s = u * (t - s) by ring,
    show t - (s + u * (t - s)) = (1 - u) * (t - s) by ring, mul_pow, mul_pow,
    show p + q + 1 = 1 + q + p by ring, pow_add, pow_add, pow_one]
  field_simp

/-- **The Euler identity at integer orders, in the `τ` variable.**  On `(s,t)` the exterior
density is the Euler kernel of the pair `(p+1, q+1)`, and it represents the product. -/
theorem integral_Ioo_exteriorDensity_mul_inv_pow {p q : ℕ} {s t : ℝ} (hst : s < t) {z : ℂ}
    (hz : 0 < z.im) :
    ∫ τ in Ioo s t, ((exteriorDensity p q s t τ : ℝ) : ℂ) * ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹
      = ((z - (s : ℂ)) ^ (p + 1))⁻¹ * ((z - (t : ℂ)) ^ (q + 1))⁻¹ := by
  have hα₁ : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hα₂ : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hc : 0 < betaConst p q := betaConst_pos p q
  have hbase := integral_betaDensity_segment_of_im_ne_zero hα₁ hα₂ s t hz.ne'
  have hexp : ∀ r : ℝ, (z - (r : ℂ)) ^ ((-(((p : ℝ) + 1) + ((q : ℝ) + 1)) : ℝ) : ℂ)
      = ((z - (r : ℂ)) ^ (p + q + 2))⁻¹ := by
    intro r
    rw [show ((-(((p : ℝ) + 1) + ((q : ℝ) + 1)) : ℝ)) = -((p + q + 2 : ℕ) : ℝ) by push_cast; ring]
    exact cpow_neg_natCast _
  have hexp1 : (z - (s : ℂ)) ^ ((-((p : ℝ) + 1) : ℝ) : ℂ) = ((z - (s : ℂ)) ^ (p + 1))⁻¹ := by
    rw [show ((-((p : ℝ) + 1) : ℝ)) = -((p + 1 : ℕ) : ℝ) by push_cast; ring]
    exact cpow_neg_natCast _
  have hexp2 : (z - (t : ℂ)) ^ ((-((q : ℝ) + 1) : ℝ) : ℂ) = ((z - (t : ℂ)) ^ (q + 1))⁻¹ := by
    rw [show ((-((q : ℝ) + 1) : ℝ)) = -((q + 1 : ℕ) : ℝ) by push_cast; ring]
    exact cpow_neg_natCast _
  have hden : ∀ u : ℝ, betaDensity ((q : ℝ) + 1) ((p : ℝ) + 1) u = u ^ q * (1 - u) ^ p := by
    intro u
    unfold betaDensity
    rw [show ((q : ℝ) + 1 - 1) = ((q : ℕ) : ℝ) by ring,
      show ((p : ℝ) + 1 - 1) = ((p : ℕ) : ℝ) by ring, Real.rpow_natCast, Real.rpow_natCast]
  simp only [hexp, hexp1, hexp2, hden, eulerBeta_natCast] at hbase
  rw [integral_Ioo_eq_integral_Ioo_unit hst
    (fun τ : ℝ => ((exteriorDensity p q s t τ : ℝ) : ℂ) * ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹)]
  have hcong : ∀ u ∈ Ioo (0 : ℝ) 1,
      (t - s) • (((exteriorDensity p q s t (s + u * (t - s)) : ℝ) : ℂ) *
          ((z - ((s + u * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹)
        = ((betaConst p q : ℝ) : ℂ) * (((u ^ q * (1 - u) ^ p : ℝ) : ℂ) *
            ((z - ((s + u * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹) := by
    intro u _
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, exteriorDensity_segment hst u,
      Complex.ofReal_mul, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioo hcong, integral_const_mul, hbase,
    show ((betaConst p q : ℝ) : ℂ) * ((((betaConst p q)⁻¹ : ℝ) : ℂ) *
          ((z - (s : ℂ)) ^ (p + 1))⁻¹ * ((z - (t : ℂ)) ^ (q + 1))⁻¹)
      = (((betaConst p q : ℝ) : ℂ) * (((betaConst p q)⁻¹ : ℝ) : ℂ)) *
          (((z - (s : ℂ)) ^ (p + 1))⁻¹ * ((z - (t : ℂ)) ^ (q + 1))⁻¹) from by ring,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]

/-- **The exterior representation.**  For `s < t` and `Im z > 0` the exterior kernel represents
the same product as the Euler kernel, with an absolutely convergent integral: the polynomial
continuation of the Euler density has degree `N - 2` and so lies in the kernel of `C_N`. -/
theorem integrable_and_integral_exteriorKernel {p q : ℕ} {s t : ℝ} (hst : s < t) {z : ℂ}
    (hz : 0 < z.im) :
    Integrable (fun τ : ℝ =>
        ((exteriorKernel p q s t τ : ℝ) : ℂ) * ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹) ∧
      ∫ τ : ℝ, ((exteriorKernel p q s t τ : ℝ) : ℂ) * ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹
        = ((z - (s : ℂ)) ^ (p + 1))⁻¹ * ((z - (t : ℂ)) ^ (q + 1))⁻¹ := by
  obtain ⟨hgint, hgzero⟩ := integral_polynomial_mul_inv_pow_eq_zero hz (exteriorPoly p q s t)
    (N := p + q + 2) (by have := natDegree_exteriorPoly_le p q s t; omega)
  have hgfun : (fun τ : ℝ =>
      (exteriorPoly p q s t).eval ((τ : ℝ) : ℂ) * ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹)
      = fun τ : ℝ => ((exteriorDensity p q s t τ : ℝ) : ℂ) * ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹ := by
    funext τ
    rw [eval_exteriorPoly]
  rw [hgfun] at hgint hgzero
  set G : ℝ → ℂ := fun τ : ℝ =>
    ((exteriorDensity p q s t τ : ℝ) : ℂ) * ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹ with hG
  have hkern : (fun τ : ℝ =>
      ((exteriorKernel p q s t τ : ℝ) : ℂ) * ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹)
      = fun τ : ℝ => -((Ioo s t)ᶜ.indicator G τ) := by
    funext τ
    by_cases hτ : τ ∈ Ioo s t
    · rw [exteriorKernel_of_mem hτ, indicator_of_notMem (by simpa using hτ)]
      simp
    · rw [exteriorKernel_of_notMem hτ, indicator_of_mem hτ, hG]
      simp only
      push_cast
      ring
  have hsplit : (∫ τ in Ioo s t, G τ) + ∫ τ in (Ioo s t)ᶜ, G τ = ∫ τ : ℝ, G τ :=
    integral_add_compl measurableSet_Ioo hgint
  rw [hgzero] at hsplit
  rw [hkern]
  refine ⟨((hgint.indicator measurableSet_Ioo.compl).neg), ?_⟩
  rw [integral_neg, integral_indicator measurableSet_Ioo.compl]
  have hval : ∫ τ in (Ioo s t)ᶜ, G τ = -∫ τ in Ioo s t, G τ := by linear_combination hsplit
  rw [hval, neg_neg]
  exact integral_Ioo_exteriorDensity_mul_inv_pow hst hz

/-! ## The two exterior rays -/

/-- The ray density `c_{p,q} v^p (1+v)^q` on `(0,∞)`: the exterior kernel in the ray coordinate
`τ = t + v (t-s)`. -/
noncomputable def rayDensity (p q : ℕ) (v : ℝ) : ℝ := betaConst p q * v ^ p * (1 + v) ^ q

lemma rayDensity_nonneg (p q : ℕ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ rayDensity p q v := by
  have hc := (betaConst_pos p q).le
  unfold rayDensity
  have h1 : 0 ≤ v ^ p := pow_nonneg hv p
  have h2 : 0 ≤ (1 + v) ^ q := pow_nonneg (by linarith) q
  positivity

lemma betaConst_comm (p q : ℕ) : betaConst p q = betaConst q p := by
  unfold betaConst
  rw [show p + q + 1 = q + p + 1 by ring]
  ring

lemma injOn_rayRight {s t : ℝ} (hst : s < t) :
    InjOn (fun v : ℝ => t + v * (t - s)) (Ioi (0 : ℝ)) := by
  intro u _ v _ h
  simp only at h
  have hd : (0 : ℝ) < t - s := by linarith
  have h2 : u * (t - s) = v * (t - s) := by linarith
  exact mul_right_cancel₀ hd.ne' h2

lemma injOn_rayLeft {s t : ℝ} (hst : s < t) :
    InjOn (fun v : ℝ => s + v * (s - t)) (Ioi (0 : ℝ)) := by
  intro u _ v _ h
  simp only at h
  have hd : (s - t) ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; linarith
  have h2 : u * (s - t) = v * (s - t) := by linarith
  exact mul_right_cancel₀ hd h2

lemma image_rayRight {s t : ℝ} (hst : s < t) :
    (fun v : ℝ => t + v * (t - s)) '' (Ioi (0 : ℝ)) = Ioi t := by
  have hd : (0 : ℝ) < t - s := by linarith
  ext τ
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_Ioi.2 (by nlinarith [mem_Ioi.1 hv])
  · intro hτ
    refine ⟨(τ - t) / (t - s), mem_Ioi.2 (div_pos (by linarith [mem_Ioi.1 hτ]) hd), ?_⟩
    simp only
    field_simp
    ring

lemma image_rayLeft {s t : ℝ} (hst : s < t) :
    (fun v : ℝ => s + v * (s - t)) '' (Ioi (0 : ℝ)) = Iio s := by
  have hd : (0 : ℝ) < t - s := by linarith
  ext τ
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_Iio.2 (by nlinarith [mem_Ioi.1 hv])
  · intro hτ
    refine ⟨(s - τ) / (t - s), mem_Ioi.2 (div_pos (by linarith [mem_Iio.1 hτ]) hd), ?_⟩
    simp only
    field_simp
    ring

lemma hasDerivAt_rayRight (s t v : ℝ) :
    HasDerivAt (fun w : ℝ => t + w * (t - s)) (t - s) v := by
  simpa using ((hasDerivAt_id v).mul_const (t - s)).const_add t

lemma hasDerivAt_rayLeft (s t v : ℝ) :
    HasDerivAt (fun w : ℝ => s + w * (s - t)) (s - t) v := by
  simpa using ((hasDerivAt_id v).mul_const (s - t)).const_add s

lemma integral_Ioi_rayRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : ℝ}
    (hst : s < t) (f : ℝ → E) :
    ∫ τ in Ioi t, f τ = ∫ v in Ioi (0 : ℝ), (t - s) • f (t + v * (t - s)) := by
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := fun v : ℝ => t + v * (t - s)) (f' := fun _ : ℝ => t - s) (s := Ioi (0 : ℝ))
    measurableSet_Ioi
    (fun v _ => (hasDerivAt_rayRight s t v).hasDerivWithinAt)
    (injOn_rayRight hst) f
  rw [image_rayRight hst] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [abs_of_pos (by linarith : (0 : ℝ) < t - s)]

lemma integral_Iio_rayLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : ℝ}
    (hst : s < t) (f : ℝ → E) :
    ∫ τ in Iio s, f τ = ∫ v in Ioi (0 : ℝ), (t - s) • f (s + v * (s - t)) := by
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := fun v : ℝ => s + v * (s - t)) (f' := fun _ : ℝ => s - t) (s := Ioi (0 : ℝ))
    measurableSet_Ioi
    (fun v _ => (hasDerivAt_rayLeft s t v).hasDerivWithinAt)
    (injOn_rayLeft hst) f
  rw [image_rayLeft hst] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [abs_of_neg (by linarith : s - t < (0 : ℝ)), neg_sub]

/-- On the right ray the exterior kernel is the ray density (for `p` odd, i.e. `α₁` even). -/
lemma exteriorKernel_rayRight {p q : ℕ} (hp : Odd p) {s t : ℝ} (hst : s < t) {v : ℝ}
    (hv : 0 < v) :
    (t - s) * exteriorKernel p q s t (t + v * (t - s)) = rayDensity p q v := by
  have hd : (0 : ℝ) < t - s := by linarith
  have hnm : (t + v * (t - s)) ∉ Ioo s t := by
    rintro ⟨-, h2⟩
    nlinarith
  rw [exteriorKernel_of_notMem hnm, exteriorDensity, rayDensity,
    show t + v * (t - s) - s = (1 + v) * (t - s) by ring,
    show t - (t + v * (t - s)) = -(v * (t - s)) by ring, mul_pow, neg_pow, mul_pow,
    hp.neg_one_pow, show p + q + 1 = 1 + q + p by ring, pow_add, pow_add, pow_one]
  field_simp

/-- On the left ray the exterior kernel is the reflected ray density (for `q` odd, i.e. `α₂`
even). -/
lemma exteriorKernel_rayLeft {p q : ℕ} (hq : Odd q) {s t : ℝ} (hst : s < t) {v : ℝ}
    (hv : 0 < v) :
    (t - s) * exteriorKernel p q s t (s + v * (s - t)) = rayDensity q p v := by
  have hd : (0 : ℝ) < t - s := by linarith
  have hnm : (s + v * (s - t)) ∉ Ioo s t := by
    rintro ⟨h1, -⟩
    nlinarith
  rw [exteriorKernel_of_notMem hnm, exteriorDensity, rayDensity, ← betaConst_comm,
    show s + v * (s - t) - s = -(v * (t - s)) by ring,
    show t - (s + v * (s - t)) = (1 + v) * (t - s) by ring, mul_pow, neg_pow, mul_pow,
    hq.neg_one_pow, show p + q + 1 = 1 + q + p by ring, pow_add, pow_add, pow_one]
  field_simp

/-- **The exterior representation in ray coordinates.**  For a pair of positive even integer
orders `(α₁, α₂) = (p+1, q+1)` (`p, q` odd) and `s < t`, the two nonnegative ray densities along
`τ = t + v(t-s)` and `τ = s + v(s-t)` represent the product.  This is the exterior kernel of
`integrable_and_integral_exteriorKernel` written in the coordinates in which it becomes a
push-forward of a fixed measure on `(0,∞)`. -/
theorem integral_rays_eq {p q : ℕ} (hp : Odd p) (hq : Odd q) {s t : ℝ} (hst : s < t) {z : ℂ}
    (hz : 0 < z.im) :
    (∫ v in Ioi (0 : ℝ), ((rayDensity p q v : ℝ) : ℂ) *
        ((z - ((t + v * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹)
      + (∫ v in Ioi (0 : ℝ), ((rayDensity q p v : ℝ) : ℂ) *
        ((z - ((s + v * (s - t) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹)
      = ((z - (s : ℂ)) ^ (p + 1))⁻¹ * ((z - (t : ℂ)) ^ (q + 1))⁻¹ := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simpa using Nat.odd_iff.1 hp
  obtain ⟨hKint, hKval⟩ := integrable_and_integral_exteriorKernel (p := p) (q := q) hst hz
  set K : ℝ → ℂ := fun τ : ℝ =>
    ((exteriorKernel p q s t τ : ℝ) : ℂ) * ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹ with hKdef
  have hKzero : ∀ τ ∈ Ioc s t, K τ = 0 := by
    intro τ hτ
    have hker : exteriorKernel p q s t τ = 0 := by
      by_cases h : τ ∈ Ioo s t
      · exact exteriorKernel_of_mem h
      · have hτt : τ = t :=
          le_antisymm hτ.2 (by
            by_contra hc
            exact h ⟨hτ.1, lt_of_le_of_ne hτ.2 (fun he => hc (le_of_eq he.symm))⟩)
        rw [exteriorKernel_of_notMem h, exteriorDensity, hτt, sub_self, zero_pow hp0]
        ring
    rw [hKdef]
    simp [hker]
  have hdisj : Disjoint (Ioc s t) (Ioi t) :=
    Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx')
  have h2 : ∫ τ in Ioi s, K τ = (∫ τ in Ioc s t, K τ) + ∫ τ in Ioi t, K τ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hst.le,
      setIntegral_union hdisj measurableSet_Ioi hKint.integrableOn hKint.integrableOn]
  have h3 : ∫ τ in Ioc s t, K τ = 0 := setIntegral_eq_zero_of_forall_eq_zero hKzero
  have h1 : (∫ τ in Iic s, K τ) + ∫ τ in Ioi s, K τ = ∫ τ : ℝ, K τ := by
    have := integral_add_compl measurableSet_Iic hKint (f := K) (s := Iic s)
    rwa [compl_Iic] at this
  rw [h2, h3, zero_add] at h1
  have hright : ∫ τ in Ioi t, K τ = ∫ v in Ioi (0 : ℝ), ((rayDensity p q v : ℝ) : ℂ) *
      ((z - ((t + v * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ := by
    rw [integral_Ioi_rayRight hst K]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [hKdef]
    simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      exteriorKernel_rayRight hp hst (mem_Ioi.1 hv)]
  have hleft : ∫ τ in Iic s, K τ = ∫ v in Ioi (0 : ℝ), ((rayDensity q p v : ℝ) : ℂ) *
      ((z - ((s + v * (s - t) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ := by
    rw [integral_Iic_eq_integral_Iio, integral_Iio_rayLeft hst K]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [hKdef]
    simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      exteriorKernel_rayLeft hq hst (mem_Ioi.1 hv)]
  rw [← hright, ← hleft, add_comm]
  rw [h1]
  exact hKval

/-! ## The weight at integer orders -/

lemma weight_natCast (n : ℕ) (τ : ℝ) : weight ((n : ℕ) : ℝ) τ = ((1 + |τ|) ^ n)⁻¹ := by
  rw [weight, Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma order_cast (p q : ℕ) : ((p : ℝ) + 1) + ((q : ℝ) + 1) = ((p + q + 2 : ℕ) : ℝ) := by
  push_cast
  ring

lemma order_cast_one (p : ℕ) : ((p : ℝ) + 1) = ((p + 1 : ℕ) : ℝ) := by
  push_cast
  ring

/-! ## The Feynman region -/

/-- The region on which the interior (Euler) kernel is used.  Its complement is the set of pairs
lying on opposite sides of `[-1, 1]`. -/
def feynmanRegion : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | -1 ≤ x.1 ∧ -1 ≤ x.2} ∪ {x : ℝ × ℝ | x.1 ≤ 1 ∧ x.2 ≤ 1}

lemma measurableSet_feynmanRegion : MeasurableSet feynmanRegion := by
  refine MeasurableSet.union ?_ ?_
  · exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  · exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)

lemma mem_compl_feynmanRegion {x : ℝ × ℝ} (h : x ∈ feynmanRegionᶜ) :
    (x.1 < -1 ∧ 1 < x.2) ∨ (1 < x.1 ∧ x.2 < -1) := by
  simp only [feynmanRegion, mem_compl_iff, mem_union, Set.mem_ofPred_eq, not_or, not_and_or,
    not_le] at h
  obtain ⟨h1, h2⟩ := h
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd h1 (by linarith)
    · exact Or.inl ⟨h1, h2⟩
  · rcases h2 with h2 | h2
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd h1 (by linarith)

lemma ne_of_mem_compl_feynmanRegion {x : ℝ × ℝ} (h : x ∈ feynmanRegionᶜ) : x.1 ≠ x.2 := by
  rcases mem_compl_feynmanRegion h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · intro he; rw [he] at h1; linarith
  · intro he; rw [he] at h1; linarith

/-! ## The real Euler segment identity -/

/-- The Euler identity at a pair of positive real base points:
`∫₀¹ u^{a-1}(1-u)^{b-1}(uA + (1-u)B)^{-(a+b)} du = B(a,b) A^{-a} B^{-b}`. -/
theorem integral_Ioo_betaDensity_segment_real (a b : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    ∫ u in Ioo (0 : ℝ) 1, betaDensity a b u * (u * A + (1 - u) * B) ^ (-(a + b))
      = eulerBeta a b * (A ^ (-a) * B ^ (-b)) := by
  have hbase := integral_Ioo_betaDensity_mul_segment a b (div_pos hB hA)
  have hcong : ∀ u ∈ Ioo (0 : ℝ) 1,
      betaDensity a b u * (u * A + (1 - u) * B) ^ (-(a + b))
        = A ^ (-(a + b)) * (betaDensity a b u * (u + (1 - u) * (B / A)) ^ (-(a + b))) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hX : (0 : ℝ) ≤ u + (1 - u) * (B / A) := by positivity
    have hseg : u * A + (1 - u) * B = A * (u + (1 - u) * (B / A)) := by
      field_simp
    rw [hseg, Real.mul_rpow hA.le hX]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcong, integral_const_mul, hbase,
    Real.div_rpow hB.le hA.le]
  have hsplit : A ^ (-(a + b)) = A ^ (-a) * A ^ (-b) := by
    rw [← Real.rpow_add hA]
    congr 1
    ring
  have hAne : A ^ (-b) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  rw [hsplit]
  field_simp

/-! ## The interior mass bound on the Feynman region -/

lemma segment_mem_Ici {s t u : ℝ} (hs : -1 ≤ s) (ht : -1 ≤ t) (hu : u ∈ Ioo (0 : ℝ) 1) :
    -1 ≤ s + u * (t - s) := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  nlinarith

lemma two_add_le (τ : ℝ) : 2 + τ ≤ 2 * (1 + |τ|) := by
  have h := le_abs_self τ
  have h2 := abs_nonneg τ
  linarith

lemma one_add_abs_le_two_mul (τ : ℝ) (hτ : -1 ≤ τ) : 1 + |τ| ≤ 2 * (2 + τ) := by
  rcases le_or_gt 0 τ with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg h]; linarith

/-- Weight comparison: `(1+|τ|)^{-n} ≤ 2^n ((2+τ)^n)⁻¹` for `τ ≥ -1`. -/
lemma weight_le_shifted (n : ℕ) {τ : ℝ} (hτ : -1 ≤ τ) :
    ((1 + |τ|) ^ n)⁻¹ ≤ 2 ^ n * ((2 + τ) ^ n)⁻¹ := by
  have hpos : (0 : ℝ) < 2 + τ := by linarith
  have hb : (0 : ℝ) < 1 + |τ| := by positivity
  have hle : (2 + τ) ^ n ≤ 2 ^ n * (1 + |τ|) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hpos.le (two_add_le τ) n
  have h1 : (0 : ℝ) < (2 + τ) ^ n := pow_pos hpos n
  have h2 : (0 : ℝ) < (1 + |τ|) ^ n := pow_pos hb n
  calc ((1 + |τ|) ^ n)⁻¹ = 2 ^ n * (2 ^ n * (1 + |τ|) ^ n)⁻¹ := by field_simp
    _ ≤ 2 ^ n * ((2 + τ) ^ n)⁻¹ := by gcongr

/-- Weight comparison in the other direction: `((2+r)^n)⁻¹ ≤ 2^n (1+|r|)^{-n}` for `r ≥ -1`. -/
lemma shifted_le_weight (n : ℕ) {r : ℝ} (hr : -1 ≤ r) :
    ((2 + r) ^ n)⁻¹ ≤ 2 ^ n * ((1 + |r|) ^ n)⁻¹ := by
  have hpos : (0 : ℝ) < 2 + r := by linarith
  have hb : (0 : ℝ) < 1 + |r| := by positivity
  have hle : (1 + |r|) ^ n ≤ 2 ^ n * (2 + r) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hb.le (one_add_abs_le_two_mul r hr) n
  have h1 : (0 : ℝ) < (2 + r) ^ n := pow_pos hpos n
  have h2 : (0 : ℝ) < (1 + |r|) ^ n := pow_pos hb n
  calc ((2 + r) ^ n)⁻¹ = 2 ^ n * (2 ^ n * (2 + r) ^ n)⁻¹ := by field_simp
    _ ≤ 2 ^ n * ((1 + |r|) ^ n)⁻¹ := by gcongr

/-- **The interior mass bound**, right branch (`s, t ≥ -1`). -/
theorem interior_weight_bound_right (p q : ℕ) {s t : ℝ} (hs : -1 ≤ s) (ht : -1 ≤ t) :
    ∫ u in Ioo (0 : ℝ) 1, betaConst p q * (u ^ q * (1 - u) ^ p) *
        weight ((p + q + 2 : ℕ) : ℝ) (s + u * (t - s))
      ≤ (4 : ℝ) ^ (p + q + 2) *
          (weight ((p + 1 : ℕ) : ℝ) s * weight ((q + 1 : ℕ) : ℝ) t) := by
  set N : ℕ := p + q + 2 with hN
  have hc : 0 < betaConst p q := betaConst_pos p q
  have hA : (0 : ℝ) < 2 + t := by linarith
  have hB : (0 : ℝ) < 2 + s := by linarith
  -- the comparison function
  set M : ℝ → ℝ := fun u => betaConst p q * (u ^ q * (1 - u) ^ p) *
    ((2 : ℝ) ^ N * ((2 + (s + u * (t - s))) ^ N)⁻¹) with hM
  have hpoly : Continuous (fun u : ℝ => betaConst p q * (u ^ q * (1 - u) ^ p)) := by fun_prop
  have hMint : IntegrableOn M (Ioo (0 : ℝ) 1) := by
    refine Integrable.mono'
      ((hpoly.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self |>.mul_const
        ((2 : ℝ) ^ N)) ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
      refine hpoly.continuousOn.mul (continuousOn_const.mul (ContinuousOn.inv₀ ?_ ?_))
      · exact (continuous_const.add (continuous_const.add
          (continuous_id.mul continuous_const))).continuousOn.pow N
      · intro u hu
        have hp0 : (0 : ℝ) < 2 + (s + u * (t - s)) := by
          have := segment_mem_Ici hs ht hu
          linarith
        exact (pow_pos hp0 N).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have hu1 : 0 < 1 - u := by linarith [hu.2]
      have hτ : -1 ≤ s + u * (t - s) := segment_mem_Ici hs ht hu
      have hpos : (0 : ℝ) < 2 + (s + u * (t - s)) := by linarith
      have hge : (1 : ℝ) ≤ (2 + (s + u * (t - s))) ^ N := one_le_pow₀ (by linarith)
      have hinv : ((2 + (s + u * (t - s))) ^ N)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]
        exact Or.inr hge
      have hd : 0 ≤ betaConst p q * (u ^ q * (1 - u) ^ p) := by positivity
      rw [hM]
      simp only
      rw [Real.norm_of_nonneg (by positivity)]
      calc betaConst p q * (u ^ q * (1 - u) ^ p) *
            ((2 : ℝ) ^ N * ((2 + (s + u * (t - s))) ^ N)⁻¹)
          ≤ betaConst p q * (u ^ q * (1 - u) ^ p) * ((2 : ℝ) ^ N * 1) := by gcongr
        _ = betaConst p q * (u ^ q * (1 - u) ^ p) * (2 : ℝ) ^ N := by ring
  -- step 1: compare the integrands
  have hstep1 : ∫ u in Ioo (0 : ℝ) 1, betaConst p q * (u ^ q * (1 - u) ^ p) *
      weight ((N : ℕ) : ℝ) (s + u * (t - s)) ≤ ∫ u in Ioo (0 : ℝ) 1, M u := by
    refine integral_mono_of_nonneg ?_ hMint ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have hu1 : 0 < 1 - u := by linarith [hu.2]
      have := weight_nonneg ((N : ℕ) : ℝ) (s + u * (t - s))
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have hu1 : 0 < 1 - u := by linarith [hu.2]
      have hτ : -1 ≤ s + u * (t - s) := segment_mem_Ici hs ht hu
      have hd : 0 ≤ betaConst p q * (u ^ q * (1 - u) ^ p) := by positivity
      rw [hM]
      simp only
      rw [weight_natCast]
      exact mul_le_mul_of_nonneg_left (weight_le_shifted N hτ) hd
  -- step 2: evaluate the comparison integral
  have hval : ∫ u in Ioo (0 : ℝ) 1, M u
      = (2 : ℝ) ^ N * (((2 + s) ^ (p + 1))⁻¹ * ((2 + t) ^ (q + 1))⁻¹) := by
    have hid := integral_Ioo_betaDensity_segment_real ((q : ℝ) + 1) ((p : ℝ) + 1) hA hB
    have hden : ∀ u : ℝ, betaDensity ((q : ℝ) + 1) ((p : ℝ) + 1) u = u ^ q * (1 - u) ^ p := by
      intro u
      unfold betaDensity
      rw [show ((q : ℝ) + 1 - 1) = ((q : ℕ) : ℝ) by ring,
        show ((p : ℝ) + 1 - 1) = ((p : ℕ) : ℝ) by ring, Real.rpow_natCast, Real.rpow_natCast]
    have hexp : ∀ x : ℝ, 0 < x →
        x ^ (-(((q : ℝ) + 1) + ((p : ℝ) + 1))) = ((x ^ N)⁻¹ : ℝ) := by
      intro x hx
      rw [show (-(((q : ℝ) + 1) + ((p : ℝ) + 1))) = -((N : ℕ) : ℝ) by rw [hN]; push_cast; ring,
        Real.rpow_neg hx.le, Real.rpow_natCast]
    have hexp1 : (2 + t) ^ (-((q : ℝ) + 1)) = (((2 + t) ^ (q + 1))⁻¹ : ℝ) := by
      rw [show (-((q : ℝ) + 1)) = -((q + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hA.le, Real.rpow_natCast]
    have hexp2 : (2 + s) ^ (-((p : ℝ) + 1)) = (((2 + s) ^ (p + 1))⁻¹ : ℝ) := by
      rw [show (-((p : ℝ) + 1)) = -((p + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hB.le, Real.rpow_natCast]
    simp only [hden, hexp1, hexp2, eulerBeta_natCast] at hid
    have hcong : ∀ u ∈ Ioo (0 : ℝ) 1, M u
        = (betaConst p q * (2 : ℝ) ^ N) *
            ((u ^ q * (1 - u) ^ p) *
              (u * (2 + t) + (1 - u) * (2 + s)) ^ (-(((q : ℝ) + 1) + ((p : ℝ) + 1)))) := by
      intro u hu
      have hτ : -1 ≤ s + u * (t - s) := segment_mem_Ici hs ht hu
      have hpos : (0 : ℝ) < 2 + (s + u * (t - s)) := by linarith
      have hseg : u * (2 + t) + (1 - u) * (2 + s) = 2 + (s + u * (t - s)) := by ring
      rw [hM]
      simp only
      rw [hseg, hexp _ hpos]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcong, integral_const_mul]
    have hcong2 : ∀ u ∈ Ioo (0 : ℝ) 1,
        (u ^ q * (1 - u) ^ p) *
            (u * (2 + t) + (1 - u) * (2 + s)) ^ (-(((q : ℝ) + 1) + ((p : ℝ) + 1)))
          = (u ^ q * (1 - u) ^ p) *
            (u * (2 + t) + (1 - u) * (2 + s)) ^ (-(((q : ℝ) + 1) + ((p : ℝ) + 1))) :=
      fun _ _ => rfl
    rw [hid, show betaConst p q * (2 : ℝ) ^ N *
        ((betaConst p q)⁻¹ * (((2 + t) ^ (q + 1))⁻¹ * ((2 + s) ^ (p + 1))⁻¹))
        = (betaConst p q * (betaConst p q)⁻¹) * ((2 : ℝ) ^ N *
            (((2 + s) ^ (p + 1))⁻¹ * ((2 + t) ^ (q + 1))⁻¹)) from by ring,
      mul_inv_cancel₀ hc.ne', one_mul]
  -- step 3: compare the shifted weights with the genuine ones
  have hfinal : (2 : ℝ) ^ N * (((2 + s) ^ (p + 1))⁻¹ * ((2 + t) ^ (q + 1))⁻¹)
      ≤ (4 : ℝ) ^ N * (weight ((p + 1 : ℕ) : ℝ) s * weight ((q + 1 : ℕ) : ℝ) t) := by
    rw [weight_natCast, weight_natCast]
    have h1 := shifted_le_weight (p + 1) hs
    have h2 := shifted_le_weight (q + 1) ht
    have hp1 : (0 : ℝ) ≤ ((2 + s) ^ (p + 1))⁻¹ := by positivity
    have hp2 : (0 : ℝ) ≤ ((2 + t) ^ (q + 1))⁻¹ := by positivity
    have hq2 : (0 : ℝ) ≤ 2 ^ (p + 1) * ((1 + |s|) ^ (p + 1))⁻¹ := by positivity
    have hmul : ((2 + s) ^ (p + 1))⁻¹ * ((2 + t) ^ (q + 1))⁻¹
        ≤ (2 ^ (p + 1) * ((1 + |s|) ^ (p + 1))⁻¹) * (2 ^ (q + 1) * ((1 + |t|) ^ (q + 1))⁻¹) :=
      mul_le_mul h1 h2 hp2 hq2
    have hpow : (2 : ℝ) ^ N * (2 ^ (p + 1) * 2 ^ (q + 1)) = (4 : ℝ) ^ N := by
      rw [← pow_add, show (p + 1) + (q + 1) = N by omega, show (4 : ℝ) = 2 * 2 by norm_num,
        mul_pow]
    calc (2 : ℝ) ^ N * (((2 + s) ^ (p + 1))⁻¹ * ((2 + t) ^ (q + 1))⁻¹)
        ≤ (2 : ℝ) ^ N * ((2 ^ (p + 1) * ((1 + |s|) ^ (p + 1))⁻¹) *
            (2 ^ (q + 1) * ((1 + |t|) ^ (q + 1))⁻¹)) := by
          exact mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = ((2 : ℝ) ^ N * (2 ^ (p + 1) * 2 ^ (q + 1))) *
            (((1 + |s|) ^ (p + 1))⁻¹ * ((1 + |t|) ^ (q + 1))⁻¹) := by ring
      _ = (4 : ℝ) ^ N * (((1 + |s|) ^ (p + 1))⁻¹ * ((1 + |t|) ^ (q + 1))⁻¹) := by rw [hpow]
  exact le_trans hstep1 (hval ▸ hfinal)

/-! ## The exterior mass bound off the Feynman region -/

/-- `∫₀^∞ v^p (P + vR)^{-(p+2)} dv = 1/((p+1) P R^{p+1})` for `P, R > 0`.  Carried over from
`OperatorTheoryNotes.CauchyProductAllEvenCorners.outer_aux_integral`. -/
theorem outer_aux_integral (p : ℕ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    IntegrableOn (fun v : ℝ => v ^ p * ((P + v * R) ^ (p + 2))⁻¹) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), v ^ p * ((P + v * R) ^ (p + 2))⁻¹
        = ((p + 1) * P * R ^ (p + 1))⁻¹ := by
  set G : ℝ → ℝ := fun v => (v / (P + v * R)) ^ (p + 1) / ((p + 1) * P) with hG
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt G (v ^ p * ((P + v * R) ^ (p + 2))⁻¹) v := by
    intro v hv
    have hv0 : (0 : ℝ) ≤ v := hv
    have hX : P + v * R ≠ 0 := by positivity
    have h := (((hasDerivAt_id v).div (((hasDerivAt_id v).mul_const R).const_add P) hX).pow
      (p + 1)).div_const ((p + 1) * P)
    convert h using 1
    · funext x
      simp [hG]
    · simp only [Pi.div_apply, id_eq, Nat.add_sub_cancel]
      push_cast
      simp only [div_pow]
      field_simp
      ring
  have hnn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ v ^ p * ((P + v * R) ^ (p + 2))⁻¹ := by
    intro v hv
    have : (0 : ℝ) < v := hv
    positivity
  have hlim : Tendsto G atTop (𝓝 ((R⁻¹) ^ (p + 1) / ((p + 1) * P))) := by
    have h1 : Tendsto (fun v : ℝ => P / v + R) atTop (𝓝 (0 + R)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add_const R
    rw [zero_add] at h1
    have h2 := ((h1.inv₀ hR.ne').pow (p + 1)).div_const ((p + 1) * P)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv
    simp only [hG]
    congr 2
    field_simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
  simp only [hG]
  field_simp
  rw [zero_div, zero_pow (Nat.succ_ne_zero p), sub_zero, one_div, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ hR.ne')]

/-- For two points on opposite sides of `[-1,1]` the right ray stays on one side of the origin.
Carried over from `OperatorTheoryNotes.CauchyProductEvenLattice.abs_affine_of`. -/
lemma abs_affine_of {a b v : ℝ} (h : (a < -1 ∧ 1 < b) ∨ (1 < a ∧ b < -1)) (hv : 0 ≤ v) :
    |b + v * (b - a)| = |b| + v * (|b| + |a|) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_pos (by nlinarith : 0 < b + v * (b - a)), abs_of_pos (by linarith : 0 < b),
      abs_of_neg (by linarith : a < 0)]
    ring
  · rw [abs_of_neg (by nlinarith : b + v * (b - a) < 0), abs_of_neg (by linarith : b < 0),
      abs_of_pos (by linarith : 0 < a)]
    ring

/-- **The exterior mass bound.**  For two points on opposite sides of `[-1,1]` the weighted mass
of the right ray density is bounded by `c_{p,q} 2^N (1+|a|)^{-(p+1)} (1+|b|)^{-(q+1)}`. -/
theorem outer_weight_bound (p q : ℕ) {a b : ℝ}
    (h : (a < -1 ∧ 1 < b) ∨ (1 < a ∧ b < -1)) :
    IntegrableOn (fun v : ℝ =>
        rayDensity p q v * weight ((p + q + 2 : ℕ) : ℝ) (b + v * (b - a))) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), rayDensity p q v * weight ((p + q + 2 : ℕ) : ℝ) (b + v * (b - a))
        ≤ betaConst p q * 2 ^ (p + q + 2) *
            (weight ((p + 1 : ℕ) : ℝ) a * weight ((q + 1 : ℕ) : ℝ) b) := by
  set N : ℕ := p + q + 2 with hN
  have hab : 1 ≤ |b| ∧ 1 ≤ |a| := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_pos (by linarith : 0 < b), abs_of_neg (by linarith : a < 0)]
      constructor <;> linarith
    · rw [abs_of_neg (by linarith : b < 0), abs_of_pos (by linarith : 0 < a)]
      constructor <;> linarith
  set P : ℝ := |b| with hPdef
  set R : ℝ := |b| + |a| with hRdef
  have hP : 0 < P := by rw [hPdef]; linarith [hab.1]
  have hR : 0 < R := by rw [hRdef]; linarith [hab.1, hab.2]
  have hc : 0 < betaConst p q := betaConst_pos p q
  obtain ⟨hI, hE⟩ := outer_aux_integral p hP hR
  set C : ℝ := betaConst p q * (P ^ q)⁻¹ with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hpt : ∀ v ∈ Ioi (0 : ℝ),
      rayDensity p q v * weight ((N : ℕ) : ℝ) (b + v * (b - a))
        ≤ C * (v ^ p * ((P + v * R) ^ (p + 2))⁻¹) := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    set X : ℝ := P + v * R with hX
    have hX0 : 0 < X := by rw [hX]; positivity
    have habs : |b + v * (b - a)| = X := by
      rw [abs_affine_of h hv0.le, hX, hPdef, hRdef]
    rw [weight_natCast, habs]
    have h1 : ((1 + X) ^ N)⁻¹ ≤ (X ^ N)⁻¹ :=
      inv_anti₀ (pow_pos hX0 N) (pow_le_pow_left₀ hX0.le (by linarith) N)
    have h2 : (1 + v) ^ q * (X ^ N)⁻¹ ≤ (P ^ q)⁻¹ * (X ^ (p + 2))⁻¹ := by
      have hq : ((1 + v) * P) ^ q ≤ X ^ q := by
        refine pow_le_pow_left₀ (by positivity) ?_ q
        rw [hX, hRdef, hPdef]
        nlinarith [abs_nonneg a, hab.1]
      rw [mul_pow] at hq
      have hq' : (1 + v) ^ q ≤ X ^ q / P ^ q := by
        rw [le_div_iff₀ (by positivity)]
        exact hq
      calc (1 + v) ^ q * (X ^ N)⁻¹ ≤ X ^ q / P ^ q * (X ^ N)⁻¹ := by gcongr
        _ = (P ^ q)⁻¹ * (X ^ (p + 2))⁻¹ := by
            rw [hN, show p + q + 2 = (p + 2) + q by ring, pow_add]
            field_simp
    have hray : rayDensity p q v * ((1 + X) ^ N)⁻¹ ≤ rayDensity p q v * (X ^ N)⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (rayDensity_nonneg p q hv0.le)
    refine hray.trans ?_
    rw [rayDensity, hC]
    calc betaConst p q * v ^ p * (1 + v) ^ q * (X ^ N)⁻¹
        = betaConst p q * v ^ p * ((1 + v) ^ q * (X ^ N)⁻¹) := by ring
      _ ≤ betaConst p q * v ^ p * ((P ^ q)⁻¹ * (X ^ (p + 2))⁻¹) := by
          have : (0 : ℝ) ≤ betaConst p q * v ^ p := by positivity
          exact mul_le_mul_of_nonneg_left h2 this
      _ = betaConst p q * (P ^ q)⁻¹ * (v ^ p * ((P + v * R) ^ (p + 2))⁻¹) := by
          rw [hX]; ring
  have hmeas : AEStronglyMeasurable (fun v : ℝ =>
      rayDensity p q v * weight ((N : ℕ) : ℝ) (b + v * (b - a)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous (rayDensity p q) := by unfold rayDensity; fun_prop
    exact h1.mul ((continuous_weight _).comp (by fun_prop))
  have hInt : IntegrableOn (fun v : ℝ =>
      rayDensity p q v * weight ((N : ℕ) : ℝ) (b + v * (b - a))) (Ioi 0) := by
    refine Integrable.mono' (hI.const_mul C) hmeas
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_))
    have hv0 : (0 : ℝ) < v := hv
    rw [Real.norm_of_nonneg (mul_nonneg (rayDensity_nonneg p q hv0.le) (weight_nonneg _ _))]
    exact hpt v hv
  refine ⟨hInt, ?_⟩
  refine (setIntegral_mono_on hInt (hI.const_mul C) measurableSet_Ioi hpt).trans ?_
  rw [integral_const_mul, hE]
  have hwa : ((2 * R) ^ (p + 1))⁻¹ ≤ weight ((p + 1 : ℕ) : ℝ) a := by
    rw [weight_natCast]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [hRdef]
    linarith [hab.1]
  have hwb : ((2 * P) ^ (q + 1))⁻¹ ≤ weight ((q + 1 : ℕ) : ℝ) b := by
    rw [weight_natCast]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [hPdef]
    linarith [hab.1]
  have hfac : ((p + 1 : ℝ) * P * R ^ (p + 1))⁻¹ ≤ (P * R ^ (p + 1))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    have h1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    nlinarith [show (0 : ℝ) < P * R ^ (p + 1) by positivity]
  have e : (2 : ℝ) ^ N * (((2 * R) ^ (p + 1))⁻¹ * ((2 * P) ^ (q + 1))⁻¹)
      = (P ^ q)⁻¹ * (P * R ^ (p + 1))⁻¹ := by
    rw [hN, show p + q + 2 = (p + 1) + (q + 1) by ring, pow_add, mul_pow, mul_pow,
      pow_succ P q]
    field_simp
  calc C * ((p + 1 : ℝ) * P * R ^ (p + 1))⁻¹
      ≤ C * (P * R ^ (p + 1))⁻¹ := mul_le_mul_of_nonneg_left hfac hC0
    _ = betaConst p q * ((2 : ℝ) ^ N *
          (((2 * R) ^ (p + 1))⁻¹ * ((2 * P) ^ (q + 1))⁻¹)) := by rw [e, hC]; ring
    _ ≤ betaConst p q * ((2 : ℝ) ^ N *
          (weight ((p + 1 : ℕ) : ℝ) a * weight ((q + 1 : ℕ) : ℝ) b)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hc.le
        exact mul_le_mul hwa hwb (by positivity) (weight_nonneg _ _)
    _ = betaConst p q * 2 ^ (p + q + 2) *
          (weight ((p + 1 : ℕ) : ℝ) a * weight ((q + 1 : ℕ) : ℝ) b) := by rw [hN]; ring

/-! ## The three pieces of the hybrid measure -/

lemma continuous_inv_pow_sub_ofReal {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    Continuous (fun τ : ℝ => ((z - (τ : ℂ)) ^ n)⁻¹) :=
  ((continuous_const.sub Complex.continuous_ofReal).pow n).inv₀
    (fun τ => pow_ne_zero n (sub_ofReal_ne_zero hz τ))

lemma norm_inv_pow_le_weight (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) (τ : ℝ) :
    ‖((z - (τ : ℂ)) ^ n)⁻¹‖ ≤ kappa z ^ ((n : ℕ) : ℝ) * weight ((n : ℕ) : ℝ) τ := by
  have h := norm_cpow_sub_le (α := ((n : ℕ) : ℝ)) (by positivity) hz τ
  rwa [cpow_neg_natCast n] at h

/-- The Beta probability measure at the integer orders `(p+1, q+1)`. -/
noncomputable def hybridBeta (p q : ℕ) : Measure ℝ :=
  betaProbability ((p : ℝ) + 1) ((q : ℝ) + 1)

lemma isFiniteMeasure_hybridBeta (p q : ℕ) : IsFiniteMeasure (hybridBeta p q) :=
  isFiniteMeasure_betaProbability (by positivity) (by positivity)

lemma integral_hybridBeta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : ℕ)
    (g : ℝ → E) :
    ∫ u, g u ∂(hybridBeta p q)
      = ∫ u in Ioo (0 : ℝ) 1, (betaConst p q * (u ^ q * (1 - u) ^ p)) • g u := by
  rw [hybridBeta, integral_betaProbability]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  congr 1
  rw [eulerBeta_natCast, inv_inv]
  congr 1
  unfold betaDensity
  rw [show ((q : ℝ) + 1 - 1) = ((q : ℕ) : ℝ) by ring,
    show ((p : ℝ) + 1 - 1) = ((p : ℕ) : ℝ) by ring, Real.rpow_natCast, Real.rpow_natCast]

/-- The ray measure `c_{p,q} v^p (1+v)^q dv` on `(0,∞)`; an infinite measure. -/
noncomputable def rayMeasure (p q : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun v => ENNReal.ofReal (rayDensity p q v))

instance instSFiniteRayMeasure (p q : ℕ) : SFinite (rayMeasure p q) := by
  unfold rayMeasure
  infer_instance

lemma measurable_rayDensity_toNNReal (p q : ℕ) :
    Measurable (fun v : ℝ => (rayDensity p q v).toNNReal) :=
  ((by unfold rayDensity; fun_prop : Continuous (rayDensity p q)).measurable).real_toNNReal

lemma integral_rayMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : ℕ)
    (g : ℝ → E) :
    ∫ v, g v ∂(rayMeasure p q) = ∫ v in Ioi (0 : ℝ), rayDensity p q v • g v := by
  rw [rayMeasure,
    show (fun v : ℝ => ENNReal.ofReal (rayDensity p q v))
        = (fun v : ℝ => (((rayDensity p q v).toNNReal : NNReal) : ENNReal)) from rfl,
    integral_withDensity_eq_integral_smul (measurable_rayDensity_toNNReal p q)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (rayDensity_nonneg p q (le_of_lt hv))]

lemma integrable_rayMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : ℕ)
    {g : ℝ → E} (h : IntegrableOn (fun v : ℝ => rayDensity p q v • g v) (Ioi 0)) :
    Integrable g (rayMeasure p q) := by
  rw [rayMeasure,
    show (fun v : ℝ => ENNReal.ofReal (rayDensity p q v))
        = (fun v : ℝ => (((rayDensity p q v).toNNReal : NNReal) : ENNReal)) from rfl,
    integrable_withDensity_iff_integrable_smul (measurable_rayDensity_toNNReal p q)]
  refine IntegrableOn.congr_fun h (fun v hv => ?_) measurableSet_Ioi
  rw [NNReal.smul_def, Real.coe_toNNReal _ (rayDensity_nonneg p q (le_of_lt hv))]

/-- The right outer ray map `((s,t),v) ↦ t + v (t - s)`. -/
def outerMapRight (x : (ℝ × ℝ) × ℝ) : ℝ := x.1.2 + x.2 * (x.1.2 - x.1.1)

/-- The left outer ray map `((s,t),v) ↦ s + v (s - t)`. -/
def outerMapLeft (x : (ℝ × ℝ) × ℝ) : ℝ := x.1.1 + x.2 * (x.1.1 - x.1.2)

lemma continuous_outerMapRight : Continuous outerMapRight := by
  unfold outerMapRight; fun_prop

lemma continuous_outerMapLeft : Continuous outerMapLeft := by
  unfold outerMapLeft; fun_prop

/-- **The hybrid representing measure** at the pair of even orders `(p+1, q+1)`: the interior
(Euler) superposition over the Feynman region, plus the two exterior rays over its complement. -/
noncomputable def evenHybridMeasure (p q : ℕ) (μ₁ μ₂ : Measure ℝ) : Measure ℝ :=
  ((((μ₁.prod μ₂).restrict feynmanRegion).prod (hybridBeta p q)).map segMap)
  + ((((μ₁.prod μ₂).restrict feynmanRegionᶜ).prod (rayMeasure p q)).map outerMapRight)
  + ((((μ₁.prod μ₂).restrict feynmanRegionᶜ).prod (rayMeasure q p)).map outerMapLeft)

/-! ## The generic piece lemmas -/

lemma lintegral_weight_piece_le {n : ℕ} {α₁ α₂ : ℝ} {μ₁ μ₂ : Measure ℝ} [SigmaFinite μ₁]
    [SigmaFinite μ₂] {ρ : Measure ℝ} [SFinite ρ] {φ : (ℝ × ℝ) × ℝ → ℝ} (hφ : Continuous φ)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {C : ℝ}
    (hb : ∀ x ∈ S, ∫⁻ v, ENNReal.ofReal (weight ((n : ℕ) : ℝ) (φ (x, v))) ∂ρ
        ≤ ENNReal.ofReal C * (ENNReal.ofReal (weight α₁ x.1) * ENNReal.ofReal (weight α₂ x.2))) :
    ∫⁻ τ, ENNReal.ofReal (weight ((n : ℕ) : ℝ) τ)
        ∂((((μ₁.prod μ₂).restrict S).prod ρ).map φ)
      ≤ ENNReal.ofReal C * ((∫⁻ s, ENNReal.ofReal (weight α₁ s) ∂μ₁) *
          ∫⁻ t, ENNReal.ofReal (weight α₂ t) ∂μ₂) := by
  have hmeas : Measurable fun τ : ℝ => ENNReal.ofReal (weight ((n : ℕ) : ℝ) τ) :=
    (continuous_weight _).measurable.ennreal_ofReal
  calc ∫⁻ τ, ENNReal.ofReal (weight ((n : ℕ) : ℝ) τ)
        ∂((((μ₁.prod μ₂).restrict S).prod ρ).map φ)
      = ∫⁻ y, ENNReal.ofReal (weight ((n : ℕ) : ℝ) (φ y))
          ∂(((μ₁.prod μ₂).restrict S).prod ρ) := lintegral_map hmeas hφ.measurable
    _ = ∫⁻ x, ∫⁻ v, ENNReal.ofReal (weight ((n : ℕ) : ℝ) (φ (x, v))) ∂ρ
          ∂((μ₁.prod μ₂).restrict S) :=
        lintegral_prod _ (hmeas.comp hφ.measurable).aemeasurable
    _ ≤ ∫⁻ x, ENNReal.ofReal C * (ENNReal.ofReal (weight α₁ x.1) *
          ENNReal.ofReal (weight α₂ x.2)) ∂((μ₁.prod μ₂).restrict S) :=
        setLIntegral_mono' hS hb
    _ ≤ ∫⁻ x, ENNReal.ofReal C * (ENNReal.ofReal (weight α₁ x.1) *
          ENNReal.ofReal (weight α₂ x.2)) ∂(μ₁.prod μ₂) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (weight α₁ x.1) *
          ENNReal.ofReal (weight α₂ x.2) ∂(μ₁.prod μ₂) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        rw [lintegral_prod_mul ((continuous_weight α₁).measurable.ennreal_ofReal).aemeasurable
          ((continuous_weight α₂).measurable.ennreal_ofReal).aemeasurable]

lemma lintegral_le_of_integral_le {ρ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f ρ)
    (hnn : ∀ v, 0 ≤ f v) {c : ℝ} (h : ∫ v, f v ∂ρ ≤ c) :
    ∫⁻ v, ENNReal.ofReal (f v) ∂ρ ≤ ENNReal.ofReal c := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hnn)]
  exact ENNReal.ofReal_le_ofReal h

lemma piece_integral {n : ℕ} {α₁ α₂ : ℝ} {μ₁ μ₂ : Measure ℝ} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {ρ : Measure ℝ} [SFinite ρ] {φ : (ℝ × ℝ) × ℝ → ℝ} (hφ : Continuous φ)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {z : ℂ} (hz : z.im ≠ 0) {C : ℝ}
    (hm₁ : MemM α₁ μ₁) (hm₂ : MemM α₂ μ₂)
    (hsl : ∀ x ∈ S, Integrable (fun v : ℝ => weight ((n : ℕ) : ℝ) (φ (x, v))) ρ)
    (hb : ∀ x ∈ S, ∫ v, weight ((n : ℕ) : ℝ) (φ (x, v)) ∂ρ
        ≤ C * (weight α₁ x.1 * weight α₂ x.2)) :
    Integrable (fun τ : ℝ => ((z - (τ : ℂ)) ^ n)⁻¹)
        ((((μ₁.prod μ₂).restrict S).prod ρ).map φ) ∧
      ∫ τ : ℝ, ((z - (τ : ℂ)) ^ n)⁻¹ ∂((((μ₁.prod μ₂).restrict S).prod ρ).map φ)
        = ∫ x in S, (∫ v, ((z - ((φ (x, v) : ℝ) : ℂ)) ^ n)⁻¹ ∂ρ) ∂(μ₁.prod μ₂) ∧
      Integrable (fun x : ℝ × ℝ => ∫ v, ((z - ((φ (x, v) : ℝ) : ℂ)) ^ n)⁻¹ ∂ρ)
        ((μ₁.prod μ₂).restrict S) := by
  have hcf : Continuous (fun τ : ℝ => ((z - (τ : ℂ)) ^ n)⁻¹) := continuous_inv_pow_sub_ofReal hz n
  have hFmeas : AEStronglyMeasurable (fun y : (ℝ × ℝ) × ℝ => ((z - ((φ y : ℝ) : ℂ)) ^ n)⁻¹)
      (((μ₁.prod μ₂).restrict S).prod ρ) := (hcf.comp hφ).aestronglyMeasurable
  have hκ : (0 : ℝ) ≤ kappa z ^ ((n : ℕ) : ℝ) := Real.rpow_nonneg (kappa_pos z).le _
  have hslice : ∀ x ∈ S, Integrable (fun v : ℝ => ((z - ((φ (x, v) : ℝ) : ℂ)) ^ n)⁻¹) ρ := by
    intro x hx
    refine Integrable.mono' ((hsl x hx).const_mul (kappa z ^ ((n : ℕ) : ℝ)))
      ((hcf.comp (hφ.comp (by fun_prop : Continuous fun v : ℝ => (x, v)))).aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    exact norm_inv_pow_le_weight n hz (φ (x, v))
  have hF : Integrable (fun y : (ℝ × ℝ) × ℝ => ((z - ((φ y : ℝ) : ℂ)) ^ n)⁻¹)
      (((μ₁.prod μ₂).restrict S).prod ρ) := by
    refine (integrable_prod_iff hFmeas).2 ⟨(ae_restrict_iff' hS).2
      (Eventually.of_forall fun x hx => hslice x hx), ?_⟩
    refine Integrable.mono'
      (((hm₁.mul_prod hm₂).const_mul (kappa z ^ ((n : ℕ) : ℝ) * C)).restrict (s := S))
      hFmeas.norm.integral_prod_right' ((ae_restrict_iff' hS).2 (Eventually.of_forall
        fun x hx => ?_))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hstep : ∫ v, ‖((z - ((φ (x, v) : ℝ) : ℂ)) ^ n)⁻¹‖ ∂ρ
        ≤ kappa z ^ ((n : ℕ) : ℝ) * ∫ v, weight ((n : ℕ) : ℝ) (φ (x, v)) ∂ρ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _)
        ((hsl x hx).const_mul _) (Eventually.of_forall fun v => ?_)
      exact norm_inv_pow_le_weight n hz (φ (x, v))
    calc ∫ v, ‖((z - ((φ (x, v) : ℝ) : ℂ)) ^ n)⁻¹‖ ∂ρ
        ≤ kappa z ^ ((n : ℕ) : ℝ) * ∫ v, weight ((n : ℕ) : ℝ) (φ (x, v)) ∂ρ := hstep
      _ ≤ kappa z ^ ((n : ℕ) : ℝ) * (C * (weight α₁ x.1 * weight α₂ x.2)) :=
          mul_le_mul_of_nonneg_left (hb x hx) hκ
      _ = kappa z ^ ((n : ℕ) : ℝ) * C * (weight α₁ x.1 * weight α₂ x.2) := by ring
  refine ⟨(integrable_map_measure hcf.aestronglyMeasurable hφ.measurable.aemeasurable).2 hF,
    ?_, hF.integral_prod_left⟩
  rw [integral_map hφ.measurable.aemeasurable hcf.aestronglyMeasurable, integral_prod _ hF]

/-! ## The ray identity on both half planes -/

theorem integral_rays_eq' {p q : ℕ} (hp : Odd p) (hq : Odd q) {s t : ℝ} (hne : s ≠ t) {z : ℂ}
    (hz : 0 < z.im) :
    (∫ v in Ioi (0 : ℝ), ((rayDensity p q v : ℝ) : ℂ) *
        ((z - ((t + v * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹)
      + (∫ v in Ioi (0 : ℝ), ((rayDensity q p v : ℝ) : ℂ) *
        ((z - ((s + v * (s - t) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹)
      = ((z - (s : ℂ)) ^ (p + 1))⁻¹ * ((z - (t : ℂ)) ^ (q + 1))⁻¹ := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact integral_rays_eq hp hq h hz
  · have hswap := integral_rays_eq hq hp h hz
    rw [show q + p + 2 = p + q + 2 by ring] at hswap
    linear_combination hswap

theorem integral_rays_eq_of_im_ne_zero {p q : ℕ} (hp : Odd p) (hq : Odd q) {s t : ℝ}
    (hne : s ≠ t) {z : ℂ} (hz : z.im ≠ 0) :
    (∫ v in Ioi (0 : ℝ), ((rayDensity p q v : ℝ) : ℂ) *
        ((z - ((t + v * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹)
      + (∫ v in Ioi (0 : ℝ), ((rayDensity q p v : ℝ) : ℂ) *
        ((z - ((s + v * (s - t) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹)
      = ((z - (s : ℂ)) ^ (p + 1))⁻¹ * ((z - (t : ℂ)) ^ (q + 1))⁻¹ := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · set z' : ℂ := (starRingEnd ℂ) z with hz'
    have hz'im : 0 < z'.im := by rw [hz']; simpa using hneg
    have hconj : ∀ (r : ℝ) (n : ℕ),
        ((z - (r : ℂ)) ^ n)⁻¹ = (starRingEnd ℂ) (((z' - (r : ℂ)) ^ n)⁻¹) := by
      intro r n
      rw [map_inv₀, map_pow, hz']
      congr 2
      simp
    have hbase := integral_rays_eq' hp hq hne hz'im
    have hL1 : (∫ v in Ioi (0 : ℝ), ((rayDensity p q v : ℝ) : ℂ) *
          ((z - ((t + v * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹)
        = (starRingEnd ℂ) (∫ v in Ioi (0 : ℝ), ((rayDensity p q v : ℝ) : ℂ) *
            ((z' - ((t + v * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹) := by
      rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← hconj]
    have hL2 : (∫ v in Ioi (0 : ℝ), ((rayDensity q p v : ℝ) : ℂ) *
          ((z - ((s + v * (s - t) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹)
        = (starRingEnd ℂ) (∫ v in Ioi (0 : ℝ), ((rayDensity q p v : ℝ) : ℂ) *
            ((z' - ((s + v * (s - t) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹) := by
      rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← hconj]
    rw [hL1, hL2, ← map_add, hbase, map_mul, ← hconj s (p + 1), ← hconj t (q + 1)]
  · exact integral_rays_eq' hp hq hne hpos

/-! ## The interior mass bound on the whole Feynman region -/

lemma weight_neg (α τ : ℝ) : weight α (-τ) = weight α τ := by
  rw [weight, weight, abs_neg]

theorem interior_weight_bound (p q : ℕ) {s t : ℝ} (hreg : (s, t) ∈ feynmanRegion) :
    ∫ u in Ioo (0 : ℝ) 1, betaConst p q * (u ^ q * (1 - u) ^ p) *
        weight ((p + q + 2 : ℕ) : ℝ) (s + u * (t - s))
      ≤ (4 : ℝ) ^ (p + q + 2) *
          (weight ((p + 1 : ℕ) : ℝ) s * weight ((q + 1 : ℕ) : ℝ) t) := by
  rcases hreg with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact interior_weight_bound_right p q hs ht
  · have hbase := interior_weight_bound_right p q (s := -s) (t := -t) (by linarith) (by linarith)
    have hcong : ∀ u ∈ Ioo (0 : ℝ) 1,
        betaConst p q * (u ^ q * (1 - u) ^ p) *
            weight ((p + q + 2 : ℕ) : ℝ) (-s + u * (-t - -s))
          = betaConst p q * (u ^ q * (1 - u) ^ p) *
            weight ((p + q + 2 : ℕ) : ℝ) (s + u * (t - s)) := by
      intro u _
      rw [show -s + u * (-t - -s) = -(s + u * (t - s)) by ring, weight_neg]
    rw [setIntegral_congr_fun measurableSet_Ioo hcong, weight_neg, weight_neg] at hbase
    exact hbase

/-! ## The hybrid measure represents the product -/

lemma integrable_inv_pow_of_memM {n : ℕ} {μ : Measure ℝ} (h : MemM ((n : ℕ) : ℝ) μ) {z : ℂ}
    (hz : z.im ≠ 0) : Integrable (fun τ : ℝ => ((z - (τ : ℂ)) ^ n)⁻¹) μ := by
  have h2 := integrable_cpow_sub (α := ((n : ℕ) : ℝ)) (by positivity) h hz
  simpa only [cpow_neg_natCast] using h2

lemma integral_hybridBeta_inv_pow {p q : ℕ} (x : ℝ × ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ v, ((z - ((segMap (x, v) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ ∂(hybridBeta p q)
      = ((z - (x.1 : ℂ)) ^ (p + 1))⁻¹ * ((z - (x.2 : ℂ)) ^ (q + 1))⁻¹ := by
  have hbase := integral_betaProbability_cpow (α₁ := (p : ℝ) + 1) (α₂ := (q : ℝ) + 1)
    (by positivity) (by positivity) x.1 x.2 hz
  have hexp : ∀ r : ℝ, (z - (r : ℂ)) ^ ((-(((p : ℝ) + 1) + ((q : ℝ) + 1)) : ℝ) : ℂ)
      = ((z - (r : ℂ)) ^ (p + q + 2))⁻¹ := by
    intro r
    rw [show ((-(((p : ℝ) + 1) + ((q : ℝ) + 1)) : ℝ)) = -((p + q + 2 : ℕ) : ℝ) by push_cast; ring]
    exact cpow_neg_natCast _
  have hexp1 : (z - (x.1 : ℂ)) ^ ((-((p : ℝ) + 1) : ℝ) : ℂ) = ((z - (x.1 : ℂ)) ^ (p + 1))⁻¹ := by
    rw [show ((-((p : ℝ) + 1) : ℝ)) = -((p + 1 : ℕ) : ℝ) by push_cast; ring]
    exact cpow_neg_natCast _
  have hexp2 : (z - (x.2 : ℂ)) ^ ((-((q : ℝ) + 1) : ℝ) : ℂ) = ((z - (x.2 : ℂ)) ^ (q + 1))⁻¹ := by
    rw [show ((-((q : ℝ) + 1) : ℝ)) = -((q + 1 : ℕ) : ℝ) by push_cast; ring]
    exact cpow_neg_natCast _
  simp only [hexp, hexp1, hexp2] at hbase
  rw [hybridBeta, ← hbase]
  rfl

lemma integral_hybridBeta_weight {p q : ℕ} (x : ℝ × ℝ) :
    ∫ v, weight ((p + q + 2 : ℕ) : ℝ) (segMap (x, v)) ∂(hybridBeta p q)
      = ∫ u in Ioo (0 : ℝ) 1, betaConst p q * (u ^ q * (1 - u) ^ p) *
          weight ((p + q + 2 : ℕ) : ℝ) (x.1 + u * (x.2 - x.1)) := by
  rw [integral_hybridBeta]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [smul_eq_mul]
  rfl

lemma integrable_hybridBeta_weight {p q : ℕ} (x : ℝ × ℝ) :
    Integrable (fun v : ℝ => weight ((p + q + 2 : ℕ) : ℝ) (segMap (x, v))) (hybridBeta p q) := by
  have := isFiniteMeasure_hybridBeta p q
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (((continuous_weight _).comp (continuous_segMap.comp
      (by fun_prop : Continuous fun v : ℝ => (x, v)))).aestronglyMeasurable)
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (weight_nonneg _ _)]
  exact weight_le_one (by positivity) _

lemma integral_rayMeasure_weight_right {p q : ℕ} (x : ℝ × ℝ) :
    ∫ v, weight ((p + q + 2 : ℕ) : ℝ) (outerMapRight (x, v)) ∂(rayMeasure p q)
      = ∫ v in Ioi (0 : ℝ), rayDensity p q v *
          weight ((p + q + 2 : ℕ) : ℝ) (x.2 + v * (x.2 - x.1)) := by
  rw [integral_rayMeasure]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [smul_eq_mul]
  rfl

lemma integral_rayMeasure_weight_left {p q : ℕ} (x : ℝ × ℝ) :
    ∫ v, weight ((p + q + 2 : ℕ) : ℝ) (outerMapLeft (x, v)) ∂(rayMeasure q p)
      = ∫ v in Ioi (0 : ℝ), rayDensity q p v *
          weight ((p + q + 2 : ℕ) : ℝ) (x.1 + v * (x.1 - x.2)) := by
  rw [integral_rayMeasure]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [smul_eq_mul]
  rfl

lemma cast_swap (p q : ℕ) : ((q + p + 2 : ℕ) : ℝ) = ((p + q + 2 : ℕ) : ℝ) := by
  push_cast
  ring

/-! ## Per-piece data -/

lemma interior_piece_data {p q : ℕ} {x : ℝ × ℝ} (hx : x ∈ feynmanRegion) :
    Integrable (fun v : ℝ => weight ((p + q + 2 : ℕ) : ℝ) (segMap (x, v))) (hybridBeta p q) ∧
      ∫ v, weight ((p + q + 2 : ℕ) : ℝ) (segMap (x, v)) ∂(hybridBeta p q)
        ≤ (4 : ℝ) ^ (p + q + 2) *
            (weight ((p + 1 : ℕ) : ℝ) x.1 * weight ((q + 1 : ℕ) : ℝ) x.2) := by
  refine ⟨integrable_hybridBeta_weight x, ?_⟩
  rw [integral_hybridBeta_weight]
  exact interior_weight_bound p q hx

lemma right_ray_piece_data {p q : ℕ} {x : ℝ × ℝ} (hx : x ∈ feynmanRegionᶜ) :
    Integrable (fun v : ℝ => weight ((p + q + 2 : ℕ) : ℝ) (outerMapRight (x, v)))
        (rayMeasure p q) ∧
      ∫ v, weight ((p + q + 2 : ℕ) : ℝ) (outerMapRight (x, v)) ∂(rayMeasure p q)
        ≤ betaConst p q * 2 ^ (p + q + 2) *
            (weight ((p + 1 : ℕ) : ℝ) x.1 * weight ((q + 1 : ℕ) : ℝ) x.2) := by
  obtain ⟨hI, hE⟩ := outer_weight_bound p q (mem_compl_feynmanRegion hx)
  refine ⟨integrable_rayMeasure_iff p q ?_, ?_⟩
  · exact hI.congr_fun (fun v _ => by rw [smul_eq_mul]; rfl) measurableSet_Ioi
  · rw [integral_rayMeasure_weight_right]
    exact hE

lemma left_ray_piece_data {p q : ℕ} {x : ℝ × ℝ} (hx : x ∈ feynmanRegionᶜ) :
    Integrable (fun v : ℝ => weight ((p + q + 2 : ℕ) : ℝ) (outerMapLeft (x, v)))
        (rayMeasure q p) ∧
      ∫ v, weight ((p + q + 2 : ℕ) : ℝ) (outerMapLeft (x, v)) ∂(rayMeasure q p)
        ≤ betaConst q p * 2 ^ (q + p + 2) *
            (weight ((p + 1 : ℕ) : ℝ) x.1 * weight ((q + 1 : ℕ) : ℝ) x.2) := by
  have hswap : (x.2 < -1 ∧ 1 < x.1) ∨ (1 < x.2 ∧ x.1 < -1) := by
    rcases mem_compl_feynmanRegion hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  obtain ⟨hI, hE⟩ := outer_weight_bound q p hswap
  rw [cast_swap] at hI hE
  refine ⟨integrable_rayMeasure_iff q p ?_, ?_⟩
  · exact hI.congr_fun (fun v _ => by rw [smul_eq_mul]; rfl) measurableSet_Ioi
  · rw [integral_rayMeasure_weight_left]
    calc ∫ v in Ioi (0 : ℝ), rayDensity q p v *
          weight ((p + q + 2 : ℕ) : ℝ) (x.1 + v * (x.1 - x.2))
        ≤ betaConst q p * 2 ^ (q + p + 2) *
            (weight ((q + 1 : ℕ) : ℝ) x.2 * weight ((p + 1 : ℕ) : ℝ) x.1) := hE
      _ = betaConst q p * 2 ^ (q + p + 2) *
            (weight ((p + 1 : ℕ) : ℝ) x.1 * weight ((q + 1 : ℕ) : ℝ) x.2) := by ring

lemma rays_inner_identity {p q : ℕ} (hp : Odd p) (hq : Odd q) {x : ℝ × ℝ}
    (hx : x ∈ feynmanRegionᶜ) {z : ℂ} (hz : z.im ≠ 0) :
    (∫ v, ((z - ((outerMapRight (x, v) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ ∂(rayMeasure p q))
      + (∫ v, ((z - ((outerMapLeft (x, v) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ ∂(rayMeasure q p))
      = ((z - (x.1 : ℂ)) ^ (p + 1))⁻¹ * ((z - (x.2 : ℂ)) ^ (q + 1))⁻¹ := by
  rw [integral_rayMeasure, integral_rayMeasure]
  have h1 : ∀ v : ℝ,
      rayDensity p q v • ((z - ((outerMapRight (x, v) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹
        = ((rayDensity p q v : ℝ) : ℂ) *
            ((z - ((x.2 + v * (x.2 - x.1) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ := by
    intro v
    rw [Complex.real_smul]
    rfl
  have h2 : ∀ v : ℝ,
      rayDensity q p v • ((z - ((outerMapLeft (x, v) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹
        = ((rayDensity q p v : ℝ) : ℂ) *
            ((z - ((x.1 + v * (x.1 - x.2) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ := by
    intro v
    rw [Complex.real_smul]
    rfl
  simp only [h1, h2]
  exact integral_rays_eq_of_im_ne_zero hp hq (ne_of_mem_compl_feynmanRegion hx) hz

/-! ## The hybrid measure: mass and product identity -/

lemma lintegral_weight_bound_of {ρ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f ρ)
    (hnn : ∀ v, 0 ≤ f v) {C w₁ w₂ : ℝ} (hC : 0 ≤ C) (hw₁ : 0 ≤ w₁)
    (h : ∫ v, f v ∂ρ ≤ C * (w₁ * w₂)) :
    ∫⁻ v, ENNReal.ofReal (f v) ∂ρ
      ≤ ENNReal.ofReal C * (ENNReal.ofReal w₁ * ENNReal.ofReal w₂) := by
  rw [← ENNReal.ofReal_mul hw₁, ← ENNReal.ofReal_mul hC]
  exact lintegral_le_of_integral_le hf hnn h

/-- **The hybrid measure lies in `M⁺_{α₁+α₂}`.** -/
theorem memM_evenHybridMeasure (p q : ℕ) (μ₁ μ₂ : Measure ℝ)
    (hm₁ : MemM ((p + 1 : ℕ) : ℝ) μ₁) (hm₂ : MemM ((q + 1 : ℕ) : ℝ) μ₂) :
    MemM ((p + q + 2 : ℕ) : ℝ) (evenHybridMeasure p q μ₁ μ₂) := by
  have hsf₁ := sigmaFinite_of_memM (α := ((p + 1 : ℕ) : ℝ)) (by positivity) hm₁
  have hsf₂ := sigmaFinite_of_memM (α := ((q + 1 : ℕ) : ℝ)) (by positivity) hm₂
  have hfb := isFiniteMeasure_hybridBeta p q
  have hfin₁ : ∫⁻ s, ENNReal.ofReal (weight ((p + 1 : ℕ) : ℝ) s) ∂μ₁ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (weight_nonneg _))).1 hm₁.2
  have hfin₂ : ∫⁻ t, ENNReal.ofReal (weight ((q + 1 : ℕ) : ℝ) t) ∂μ₂ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (weight_nonneg _))).1 hm₂.2
  have hprodfin : (∫⁻ s, ENNReal.ofReal (weight ((p + 1 : ℕ) : ℝ) s) ∂μ₁) *
      (∫⁻ t, ENNReal.ofReal (weight ((q + 1 : ℕ) : ℝ) t) ∂μ₂) < ⊤ :=
    ENNReal.mul_lt_top hfin₁ hfin₂
  refine ⟨(continuous_weight _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (weight_nonneg _)), evenHybridMeasure,
    lintegral_add_measure, lintegral_add_measure]
  have hF := lintegral_weight_piece_le (n := p + q + 2) (α₁ := ((p + 1 : ℕ) : ℝ))
    (α₂ := ((q + 1 : ℕ) : ℝ)) (μ₁ := μ₁) (μ₂ := μ₂) (ρ := hybridBeta p q)
    continuous_segMap measurableSet_feynmanRegion (C := (4 : ℝ) ^ (p + q + 2))
    (fun x hx => lintegral_weight_bound_of (interior_piece_data hx).1
      (fun v => weight_nonneg _ _) (by positivity) (weight_nonneg _ _)
      (interior_piece_data hx).2)
  have hR := lintegral_weight_piece_le (n := p + q + 2) (α₁ := ((p + 1 : ℕ) : ℝ))
    (α₂ := ((q + 1 : ℕ) : ℝ)) (μ₁ := μ₁) (μ₂ := μ₂) (ρ := rayMeasure p q)
    continuous_outerMapRight measurableSet_feynmanRegion.compl
    (C := betaConst p q * 2 ^ (p + q + 2))
    (fun x hx => lintegral_weight_bound_of (right_ray_piece_data hx).1
      (fun v => weight_nonneg _ _) (by have := betaConst_pos p q; positivity)
      (weight_nonneg _ _) (right_ray_piece_data hx).2)
  have hL := lintegral_weight_piece_le (n := p + q + 2) (α₁ := ((p + 1 : ℕ) : ℝ))
    (α₂ := ((q + 1 : ℕ) : ℝ)) (μ₁ := μ₁) (μ₂ := μ₂) (ρ := rayMeasure q p)
    continuous_outerMapLeft measurableSet_feynmanRegion.compl
    (C := betaConst q p * 2 ^ (q + p + 2))
    (fun x hx => lintegral_weight_bound_of (left_ray_piece_data hx).1
      (fun v => weight_nonneg _ _) (by have := betaConst_pos q p; positivity)
      (weight_nonneg _ _) (left_ray_piece_data hx).2)
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt hF (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprodfin)
  · exact lt_of_le_of_lt hR (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprodfin)
  · exact lt_of_le_of_lt hL (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprodfin)

/-- **The product theorem at the pair of even orders `(p+1, q+1)`** (`p, q` odd). -/
theorem cauchyStieltjes_mul_evenHybrid {p q : ℕ} (hp : Odd p) (hq : Odd q) (μ₁ μ₂ : Measure ℝ)
    (hm₁ : MemM ((p + 1 : ℕ) : ℝ) μ₁) (hm₂ : MemM ((q + 1 : ℕ) : ℝ) μ₂) {z : ℂ}
    (hz : z.im ≠ 0) :
    Integrable (fun τ : ℝ => ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹) (evenHybridMeasure p q μ₁ μ₂) ∧
      (∫ s, ((z - (s : ℂ)) ^ (p + 1))⁻¹ ∂μ₁) * (∫ t, ((z - (t : ℂ)) ^ (q + 1))⁻¹ ∂μ₂)
        = ∫ τ, ((z - (τ : ℂ)) ^ (p + q + 2))⁻¹ ∂(evenHybridMeasure p q μ₁ μ₂) := by
  have hsf₁ := sigmaFinite_of_memM (α := ((p + 1 : ℕ) : ℝ)) (by positivity) hm₁
  have hsf₂ := sigmaFinite_of_memM (α := ((q + 1 : ℕ) : ℝ)) (by positivity) hm₂
  have hG : Integrable (fun x : ℝ × ℝ =>
      ((z - (x.1 : ℂ)) ^ (p + 1))⁻¹ * ((z - (x.2 : ℂ)) ^ (q + 1))⁻¹) (μ₁.prod μ₂) :=
    Integrable.mul_prod (f := fun s : ℝ => ((z - (s : ℂ)) ^ (p + 1))⁻¹)
      (g := fun t : ℝ => ((z - (t : ℂ)) ^ (q + 1))⁻¹)
      (integrable_inv_pow_of_memM hm₁ hz) (integrable_inv_pow_of_memM hm₂ hz)
  have hfb := isFiniteMeasure_hybridBeta p q
  obtain ⟨iF, eF, -⟩ := piece_integral (n := p + q + 2) (α₁ := ((p + 1 : ℕ) : ℝ))
    (α₂ := ((q + 1 : ℕ) : ℝ)) (ρ := hybridBeta p q) continuous_segMap
    measurableSet_feynmanRegion hz (C := (4 : ℝ) ^ (p + q + 2)) hm₁ hm₂
    (fun x hx => (interior_piece_data hx).1) (fun x hx => (interior_piece_data hx).2)
  obtain ⟨iR, eR, iR'⟩ := piece_integral (n := p + q + 2) (α₁ := ((p + 1 : ℕ) : ℝ))
    (α₂ := ((q + 1 : ℕ) : ℝ)) (ρ := rayMeasure p q) continuous_outerMapRight
    measurableSet_feynmanRegion.compl hz (C := betaConst p q * 2 ^ (p + q + 2)) hm₁ hm₂
    (fun x hx => (right_ray_piece_data hx).1) (fun x hx => (right_ray_piece_data hx).2)
  obtain ⟨iL, eL, iL'⟩ := piece_integral (n := p + q + 2) (α₁ := ((p + 1 : ℕ) : ℝ))
    (α₂ := ((q + 1 : ℕ) : ℝ)) (ρ := rayMeasure q p) continuous_outerMapLeft
    measurableSet_feynmanRegion.compl hz (C := betaConst q p * 2 ^ (q + p + 2)) hm₁ hm₂
    (fun x hx => (left_ray_piece_data hx).1) (fun x hx => (left_ray_piece_data hx).2)
  refine ⟨(iF.add_measure iR).add_measure iL, ?_⟩
  rw [evenHybridMeasure, integral_add_measure (iF.add_measure iR) iL,
    integral_add_measure iF iR, eF, eR, eL, add_assoc, ← integral_add iR' iL']
  have hinF : ∀ x : ℝ × ℝ,
      ∫ v, ((z - ((segMap (x, v) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ ∂(hybridBeta p q)
        = ((z - (x.1 : ℂ)) ^ (p + 1))⁻¹ * ((z - (x.2 : ℂ)) ^ (q + 1))⁻¹ :=
    fun x => integral_hybridBeta_inv_pow x hz
  simp_rw [hinF]
  have hO : ∫ x in feynmanRegionᶜ,
      ((∫ v, ((z - ((outerMapRight (x, v) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ ∂(rayMeasure p q))
        + ∫ v, ((z - ((outerMapLeft (x, v) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ ∂(rayMeasure q p))
        ∂(μ₁.prod μ₂)
      = ∫ x in feynmanRegionᶜ,
          ((z - (x.1 : ℂ)) ^ (p + 1))⁻¹ * ((z - (x.2 : ℂ)) ^ (q + 1))⁻¹ ∂(μ₁.prod μ₂) := by
    refine setIntegral_congr_fun measurableSet_feynmanRegion.compl fun x hx => ?_
    exact rays_inner_identity hp hq hx hz
  rw [hO, integral_add_compl measurableSet_feynmanRegion hG]
  exact (integral_prod_mul (fun s : ℝ => ((z - (s : ℂ)) ^ (p + 1))⁻¹)
    (fun t : ℝ => ((z - (t : ℂ)) ^ (q + 1))⁻¹)).symm

/-- **Positivity of the product of two generalised Cauchy–Stieltjes transforms on the even
lattice.**  Let `α₁ = 2m₁` and `α₂ = 2m₂` be two positive even integers.  Then for **every** pair
of positive Borel measures `μ₁, μ₂` on `ℝ` with `∫ (1+|s|)^{-2m₁} dμ₁ < ∞` and
`∫ (1+|t|)^{-2m₂} dμ₂ < ∞` — i.e. for every `μ₁ ∈ M⁺_{2m₁}(ℝ)` and `μ₂ ∈ M⁺_{2m₂}(ℝ)`, with no
finiteness, support or absolute-continuity restriction — there is a positive Borel measure
`ν ∈ M⁺_{2m₁+2m₂}(ℝ)` with `C_{2m₁}[μ₁](z) C_{2m₂}[μ₂](z) = C_{2m₁+2m₂}[ν](z)` for every `z` off
the real axis, all three integrals being absolutely convergent.  One may take
`ν = evenHybridMeasure (2m₁-1) (2m₂-1) μ₁ μ₂`, built from the exterior kernel off the Feynman
region and from the Euler kernel on it. -/
theorem exists_memM_cauchyStieltjes_mul_eq_of_even_even {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁)
    (h₂ : 1 ≤ m₂) :
    ∀ μ₁ μ₂ : Measure ℝ, MemM ((2 * m₁ : ℕ) : ℝ) μ₁ → MemM ((2 * m₂ : ℕ) : ℝ) μ₂ →
      ∃ ν : Measure ℝ, MemM ((2 * m₁ + 2 * m₂ : ℕ) : ℝ) ν ∧
        ∀ z : ℂ, z.im ≠ 0 →
          Integrable (fun τ : ℝ =>
            (z - (τ : ℂ)) ^ ((-((2 * m₁ + 2 * m₂ : ℕ) : ℝ) : ℝ) : ℂ)) ν ∧
            cauchyStieltjes ((2 * m₁ : ℕ) : ℝ) μ₁ z * cauchyStieltjes ((2 * m₂ : ℕ) : ℝ) μ₂ z
              = cauchyStieltjes ((2 * m₁ + 2 * m₂ : ℕ) : ℝ) ν z := by
  intro μ₁ μ₂ hm₁ hm₂
  obtain ⟨p, hpe⟩ : ∃ p, 2 * m₁ = p + 1 := ⟨2 * m₁ - 1, by omega⟩
  obtain ⟨q, hqe⟩ : ∃ q, 2 * m₂ = q + 1 := ⟨2 * m₂ - 1, by omega⟩
  have hp : Odd p := ⟨m₁ - 1, by omega⟩
  have hq : Odd q := ⟨m₂ - 1, by omega⟩
  rw [hpe] at hm₁
  rw [hqe] at hm₂
  rw [hpe, hqe, show p + 1 + (q + 1) = p + q + 2 by omega]
  refine ⟨evenHybridMeasure p q μ₁ μ₂, memM_evenHybridMeasure p q μ₁ μ₂ hm₁ hm₂,
    fun z hz => ⟨?_, ?_⟩⟩
  · have h := (cauchyStieltjes_mul_evenHybrid hp hq μ₁ μ₂ hm₁ hm₂ hz).1
    simpa only [cpow_neg_natCast] using h
  · rw [cauchyStieltjes_natCast, cauchyStieltjes_natCast, cauchyStieltjes_natCast]
    exact (cauchyStieltjes_mul_evenHybrid hp hq μ₁ μ₂ hm₁ hm₂ hz).2

end CauchyStieltjesUniversalPairs.EvenLatticePositivity
