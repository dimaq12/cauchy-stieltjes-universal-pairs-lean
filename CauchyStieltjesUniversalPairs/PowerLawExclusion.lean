/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.FractionalReduction

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The power-law witness, and the exclusion of the non-corner pairs above the critical line

With `M⁺_α(ℝ)` (`MemM`) and `C_α[μ]` (`cauchyStieltjes`) as in `PositivityBelowOne`, a pair of
positive orders `(α₁, α₂)` is called **universal** (`Universal`) when for *every* pair of measures
`μ₁ ∈ M⁺_{α₁}(ℝ)`, `μ₂ ∈ M⁺_{α₂}(ℝ)` the product `C_{α₁}[μ₁] · C_{α₂}[μ₂]` is the generalised
Cauchy–Stieltjes transform of order `α₁ + α₂` of some *positive* measure of the class
`M⁺_{α₁+α₂}(ℝ)`.  The quantifier over the measures is written out in the definition on purpose:
without it the notion is empty, because for restricted classes of measures — two finite measures,
two measures supported in a common half line, or one measure of compact support — positivity holds
at *all* pairs of positive orders.  The content of the characterisation is entirely in the word
*every*.

## The power-law witness

This module proves the first negative half: a universal pair is not obstructed by the power-law
test of `SignClassification`, i.e. `Universal α₁ α₂ → PowerLawSafe α₁ α₂`
(`powerLawSafe_of_universal`).  Together with `powerLawSafe_iff` this excludes every pair with
`α₁ + α₂ > 1` outside the corner triangles attached to the even lattice.

The witness is the pair of homogeneous densities

```
μ₁ = |s|^{a-1} 1_{s<0} ds,   μ₂ = t^{b-1} 1_{t>0} dt,   0 < a < α₁,  0 < b < α₂,
```

both built from the single two-parameter family `powerMeasure κ A B` (density `A |τ|^{κ-1}` on the
negative half line and `B τ^{κ-1}` on the positive one).  By the two Euler–Beta identities of
`BetaKernel` — the phase factor sitting on the integral over the *positive* half line and not on
the one over the negative half line — for `z` in the open upper half plane

```
C_{α₁}[μ₁](z) = B(a, α₁ - a) z^{a-α₁},
C_{α₂}[μ₂](z) = B(b, α₂ - b) e^{-iπb} z^{b-α₂},
```

so the product is `B(a,α₁-a) B(b,α₂-b) e^{-iπb} z^{κ - N}` with

```
κ = a + b,    N = α₁ + α₂.
```

**The homogeneity exponent is `κ = a + b`, not `a + b - 1`.**  The product is homogeneous of degree
`κ - N` in `z`, and the two-sided trial datum `A |τ|^{κ-1} 1_{τ<0} + B τ^{κ-1} 1_{τ>0}` has
transform `B(κ, N-κ) (A + B e^{-iπκ}) z^{κ-N}`; the two degrees agree exactly for `κ = a + b`.
With `κ = a + b - 1` they would differ by one power of `z`, and the side condition `κ > 0` would
become the spurious restriction `a + b > 1`.

Matching the two expressions gives, with `C = B(a,α₁-a) B(b,α₂-b) / B(κ,N-κ) > 0`, the
**phase system**

```
A sin(πκ) = C sin(πa),      B sin(πκ) = C sin(πb).
```

Both relations follow from the single trigonometric identity
`sin(πa) + sin(πb) e^{-iπ(a+b)} = sin(π(a+b)) e^{-iπb}` (`sin_phase_identity`), which is
`Real.sin_sub` in disguise: the imaginary part is an identity, and the real part is
`sin(π(a+b)) cos(πb) - cos(π(a+b)) sin(πb) = sin(πa)`.  Note which unknown carries which sine:
it is `A`, the coefficient on the *negative* half line — the side carrying the exponent `a` — whose
numerator is `sin(πa)`.  The companion relation `A sin(πκ) = C sin(π(κ - a))` is the relation for
`B`, not for `A`.

## From the phase system to the exclusion

If `A < 0` — equivalently `sin(πa) sin(πκ) < 0`, since `C > 0` — the trial datum is negative far out
on the negative half line, and no positive measure can represent the product.  The bridge is
Stieltjes–Perron uniqueness modulo polynomials of degree `< N - 1`
(`FractionalReduction.exists_polynomial_of_cauchyStieltjes_eq`, unconditional at every real order):
writing the trial datum as a difference of two members of `M⁺_N(ℝ)` and comparing with the
hypothetical representing measure `ν`, one gets a real polynomial `P` with `deg P < N - 1` and

```
0 ≤ ∫ φ dν = ∫ (P(τ) + A |τ|^{κ-1}) φ(τ) dτ   for every nonnegative test function φ ⊂ (-∞, 0).
```

The polynomial freedom is exhausted by the side condition `κ > ⌈N-1⌉` of `PowerLawSafe`: every
monomial surviving in `P` has degree `k` with `k + 1 ≤ ⌈N-1⌉ < κ`, so `A |τ|^{κ-1}` dominates `P`
at infinity, and a bump supported in `[-2λ, -λ]` for large `λ` makes the right-hand side strictly
negative.  Since the equality of the transforms is available on the upper half plane only, it is
first extended to the whole of `ℂ ∖ ℝ` by conjugation symmetry (`cauchyStieltjes_conj`), which is
where the hypothesis of the uniqueness theorem lives.

## Reuse

`MemM`, `weight`, `cauchyStieltjes`, `kappa`, `norm_cpow_sub`, `integrable_cpow_sub`,
`isLocallyFiniteMeasure_of_memM` come from `PositivityBelowOne`; `eulerBeta`, `eulerBeta_pos` and
the two half-line Euler–Beta identities `integral_Iio_abs_cpow_mul_sub_cpow`,
`integral_Ioi_cpow_mul_sub_cpow` from `BetaKernel`; `PowerLawSafe`, `powerLawSafe_comm` and
`powerLawSafe_iff` from `SignClassification`; `IsTest` from `UniquenessModuloPolynomials`; and the
uniqueness theorem itself from `FractionalReduction`.  Nothing is restated.
-/

namespace CauchyStieltjesUniversalPairs.PowerLawExclusion

open Real MeasureTheory Set Filter Topology

open CauchyStieltjesUniversalPairs.SignClassification

open CauchyStieltjesUniversalPairs.BetaKernel

open CauchyStieltjesUniversalPairs.PositivityBelowOne

open CauchyStieltjesUniversalPairs.UniquenessModuloPolynomials

open CauchyStieltjesUniversalPairs.FractionalReduction

/-! ## Universality of an exponent pair -/

/-- **Universality of a pair of orders.**  The pair `(α₁, α₂)` is universal when for *every*
`μ₁ ∈ M⁺_{α₁}(ℝ)` and *every* `μ₂ ∈ M⁺_{α₂}(ℝ)` the product of the two generalised
Cauchy–Stieltjes transforms is the transform of order `α₁ + α₂` of a positive measure of the class
`M⁺_{α₁+α₂}(ℝ)`.

The quantifier over the measures is part of the definition.  Dropping it would make the notion
vacuous: for two finite measures, for two measures supported in a common half line, or when one of
them has compact support, a positive representing measure exists at *every* pair of positive
orders.  The characterisation of the universal pairs is a statement about the full class
`M⁺_α(ℝ) = {μ ≥ 0 : ∫ (1+|τ|)^{-α} dμ < ∞}`, with no finiteness, support or absolute-continuity
restriction. -/
def Universal (α₁ α₂ : ℝ) : Prop :=
  ∀ μ₁ μ₂ : Measure ℝ, MemM α₁ μ₁ → MemM α₂ μ₂ →
    ∃ ν : Measure ℝ, MemM (α₁ + α₂) ν ∧
      ∀ z : ℂ, z.im ≠ 0 →
        cauchyStieltjes α₁ μ₁ z * cauchyStieltjes α₂ μ₂ z = cauchyStieltjes (α₁ + α₂) ν z

/-- Universality is symmetric in the two orders. -/
theorem Universal.swap {α₁ α₂ : ℝ} (h : Universal α₁ α₂) : Universal α₂ α₁ := by
  intro μ₁ μ₂ hm₁ hm₂
  obtain ⟨ν, hν, hz⟩ := h μ₂ μ₁ hm₂ hm₁
  refine ⟨ν, ?_, fun z hzim => ?_⟩
  · rw [add_comm α₂ α₁]; exact hν
  · rw [add_comm α₂ α₁, mul_comm]; exact hz z hzim

/-! ## Conjugation symmetry of the transform -/

lemma arg_ne_pi_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : w.arg ≠ π := by
  intro h
  rw [Complex.arg_eq_pi_iff] at h
  exact hw h.2

lemma conj_cpow_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) (c : ℝ) :
    (starRingEnd ℂ) (w ^ ((c : ℝ) : ℂ)) = ((starRingEnd ℂ) w) ^ ((c : ℝ) : ℂ) := by
  have h := Complex.cpow_conj w ((c : ℝ) : ℂ) (arg_ne_pi_of_im_ne_zero hw)
  rw [Complex.conj_ofReal] at h
  rw [h]
  simp

/-- The transform of a positive measure commutes with complex conjugation. -/
theorem cauchyStieltjes_conj (α : ℝ) (μ : Measure ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    cauchyStieltjes α μ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (cauchyStieltjes α μ z) := by
  rw [cauchyStieltjes, cauchyStieltjes, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  have him : ((z - (τ : ℂ)).im) ≠ 0 := by simpa using hz
  have hsub : ((starRingEnd ℂ) z) - (τ : ℂ) = (starRingEnd ℂ) (z - (τ : ℂ)) := by
    simp [map_sub, Complex.conj_ofReal]
  show ((starRingEnd ℂ) z - (τ : ℂ)) ^ ((-α : ℝ) : ℂ)
      = (starRingEnd ℂ) ((z - (τ : ℂ)) ^ ((-α : ℝ) : ℂ))
  rw [hsub]
  exact (conj_cpow_of_im_ne_zero him (-α)).symm

/-- Equality of two transforms on the open upper half plane propagates to the whole of `ℂ ∖ ℝ`. -/
theorem cauchyStieltjes_eq_of_eq_on_upper {N : ℝ} {sigA sigB : Measure ℝ}
    (h : ∀ z : ℂ, 0 < z.im → cauchyStieltjes N sigA z = cauchyStieltjes N sigB z) :
    ∀ z : ℂ, z.im ≠ 0 → cauchyStieltjes N sigA z = cauchyStieltjes N sigB z := by
  intro z hz
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hc : 0 < ((starRingEnd ℂ) z).im := by simpa using hneg
    have h1 := h _ hc
    rw [cauchyStieltjes_conj N sigA hz, cauchyStieltjes_conj N sigB hz] at h1
    simpa using congrArg (starRingEnd ℂ) h1
  · exact h z hpos

/-! ## The homogeneous trial measures -/

/-- The two-sided homogeneous density of degree `κ - 1`: `A |τ|^{κ-1}` for `τ < 0` and
`B τ^{κ-1}` for `τ > 0`. -/
noncomputable def powerDensity (κ A B : ℝ) (τ : ℝ) : ℝ :=
  if τ < 0 then A * |τ| ^ (κ - 1) else if 0 < τ then B * τ ^ (κ - 1) else 0

lemma measurable_powerDensity (κ A B : ℝ) : Measurable (powerDensity κ A B) := by
  have h1 : Measurable fun τ : ℝ => A * |τ| ^ (κ - 1) := by fun_prop
  have h2 : Measurable fun τ : ℝ => B * τ ^ (κ - 1) := by fun_prop
  exact Measurable.ite measurableSet_Iio h1
    (Measurable.ite measurableSet_Ioi h2 measurable_const)

lemma powerDensity_nonneg {κ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (τ : ℝ) :
    0 ≤ powerDensity κ A B τ := by
  unfold powerDensity
  split_ifs with h1 h2
  · exact mul_nonneg hA (Real.rpow_nonneg (abs_nonneg τ) _)
  · exact mul_nonneg hB (Real.rpow_nonneg h2.le _)
  · exact le_rfl

lemma abs_powerDensity_le {κ A B : ℝ} (τ : ℝ) :
    |powerDensity κ A B τ| ≤ (|A| + |B|) * |τ| ^ (κ - 1) := by
  have hr : (0 : ℝ) ≤ |τ| ^ (κ - 1) := Real.rpow_nonneg (abs_nonneg τ) _
  unfold powerDensity
  split_ifs with h1 h2
  · rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg B)) hr
  · have hab : |τ| ^ (κ - 1) = τ ^ (κ - 1) := by rw [abs_of_pos h2]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h2.le _), hab]
    rw [hab] at hr
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg A)) hr
  · simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ |A| + |B|) hr

lemma max_sub_max_neg (A : ℝ) : max A 0 - max (-A) 0 = A := by
  rcases le_total 0 A with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -A ≤ 0)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -A)]; ring

/-- The signed homogeneous datum is the difference of its positive and negative parts. -/
lemma powerDensity_sub (κ A B τ : ℝ) :
    powerDensity κ (max A 0) (max B 0) τ - powerDensity κ (max (-A) 0) (max (-B) 0) τ
      = powerDensity κ A B τ := by
  unfold powerDensity
  split_ifs with h1 h2
  · rw [← sub_mul, max_sub_max_neg]
  · rw [← sub_mul, max_sub_max_neg]
  · ring

/-- The measure with the two-sided homogeneous density of degree `κ - 1`. -/
noncomputable def powerMeasure (κ A B : ℝ) : Measure ℝ :=
  volume.withDensity (fun τ => ENNReal.ofReal (powerDensity κ A B τ))

lemma measurable_powerDensity_toNNReal (κ A B : ℝ) :
    Measurable (fun τ : ℝ => (powerDensity κ A B τ).toNNReal) :=
  (measurable_powerDensity κ A B).real_toNNReal

lemma integral_powerMeasure {κ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ τ, g τ ∂(powerMeasure κ A B) = ∫ τ : ℝ, powerDensity κ A B τ • g τ := by
  rw [powerMeasure,
    show (fun τ : ℝ => ENNReal.ofReal (powerDensity κ A B τ))
        = (fun τ : ℝ => (((powerDensity κ A B τ).toNNReal : NNReal) : ENNReal)) from rfl,
    integral_withDensity_eq_integral_smul (measurable_powerDensity_toNNReal κ A B)]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only [NNReal.smul_def]
  rw [Real.coe_toNNReal _ (powerDensity_nonneg hA hB τ)]

lemma integrable_powerMeasure_iff {κ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable g (powerMeasure κ A B)
      ↔ Integrable (fun τ : ℝ => powerDensity κ A B τ • g τ) := by
  rw [powerMeasure,
    show (fun τ : ℝ => ENNReal.ofReal (powerDensity κ A B τ))
        = (fun τ : ℝ => (((powerDensity κ A B τ).toNNReal : NNReal) : ENNReal)) from rfl,
    integrable_withDensity_iff_integrable_smul (measurable_powerDensity_toNNReal κ A B)]
  refine integrable_congr (Eventually.of_forall fun τ => ?_)
  simp only [NNReal.smul_def]
  rw [Real.coe_toNNReal _ (powerDensity_nonneg hA hB τ)]

/-! ## Integrability of the homogeneous weight -/

lemma integrable_of_integrableOn_Ioi_comp_abs {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x : ℝ => f |x|) (Ioi 0)) : Integrable (fun x : ℝ => f |x|) := by
  have int_Iic : IntegrableOn (fun x : ℝ => f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  have hu := int_Iic.union hf
  rwa [Iic_union_Ioi, integrableOn_univ] at hu

/-- `|τ|^{κ-1} (1+|τ|)^{-N}` is integrable on the line for `0 < κ < N`: the exponent `κ - 1 > -1`
makes the origin harmless and `κ - 1 - N < -1` makes the two tails converge. -/
theorem integrable_abs_rpow_mul_weight {κ N : ℝ} (hκ : 0 < κ) (hκN : κ < N) :
    Integrable (fun τ : ℝ => |τ| ^ (κ - 1) * weight N τ) := by
  have hN : 0 < N := lt_trans hκ hκN
  have hmeasf : Measurable fun x : ℝ => x ^ (κ - 1) * (1 + x) ^ (-N) := by fun_prop
  have h1 : IntegrableOn (fun x : ℝ => x ^ (κ - 1) * (1 + x) ^ (-N)) (Ioc (0 : ℝ) 1) := by
    have hbase : IntegrableOn (fun x : ℝ => x ^ (κ - 1)) (Ioc (0 : ℝ) 1) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ))
        (r := κ - 1) (by linarith)
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h
    refine hbase.mono' hmeasf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : (0 : ℝ) < x := hx.1
    have hp : (0 : ℝ) ≤ x ^ (κ - 1) := Real.rpow_nonneg hx0.le _
    have hq : (1 + x) ^ (-N) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hq0 : (0 : ℝ) ≤ (1 + x) ^ (-N) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (mul_nonneg hp hq0)]
    nlinarith
  have h2 : IntegrableOn (fun x : ℝ => x ^ (κ - 1) * (1 + x) ^ (-N)) (Ioi (1 : ℝ)) := by
    have hbase : IntegrableOn (fun x : ℝ => x ^ (κ - 1 - N)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine hbase.mono' hmeasf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hp : (0 : ℝ) ≤ x ^ (κ - 1) := Real.rpow_nonneg hx0.le _
    have hq0 : (0 : ℝ) ≤ (1 + x) ^ (-N) := Real.rpow_nonneg (by linarith) _
    have hq : (1 + x) ^ (-N) ≤ x ^ (-N) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
    have hsplit : x ^ (κ - 1 - N) = x ^ (κ - 1) * x ^ (-N) := by
      rw [show (κ - 1 - N : ℝ) = (κ - 1) + (-N) from by ring, Real.rpow_add hx0]
    rw [Real.norm_of_nonneg (mul_nonneg hp hq0), hsplit]
    exact mul_le_mul_of_nonneg_left hq hp
  have hIoi : IntegrableOn (fun x : ℝ => x ^ (κ - 1) * (1 + x) ^ (-N)) (Ioi (0 : ℝ)) := by
    have := h1.union h2
    rwa [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)] at this
  have habs : IntegrableOn (fun x : ℝ => |x| ^ (κ - 1) * (1 + |x|) ^ (-N)) (Ioi (0 : ℝ)) := by
    refine hIoi.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  have hfinal := integrable_of_integrableOn_Ioi_comp_abs
    (f := fun x : ℝ => x ^ (κ - 1) * (1 + x) ^ (-N)) habs
  refine hfinal.congr (Eventually.of_forall fun τ => ?_)
  simp [weight]

/-- The trial measure of degree `κ - 1` lies in the class `M⁺_N(ℝ)` exactly in the admissible
window `0 < κ < N`. -/
theorem memM_powerMeasure {κ N A B : ℝ} (hκ : 0 < κ) (hκN : κ < N) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    MemM N (powerMeasure κ A B) := by
  rw [MemM, integrable_powerMeasure_iff hA hB]
  have hbase := (integrable_abs_rpow_mul_weight hκ hκN).const_mul (|A| + |B|)
  refine hbase.mono' ?_ (Eventually.of_forall fun τ => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    simp only [smul_eq_mul]
    exact (measurable_powerDensity κ A B).mul (continuous_weight N).measurable
  · have hw : (0 : ℝ) ≤ weight N τ := weight_nonneg N τ
    have h := abs_powerDensity_le (κ := κ) (A := A) (B := B) τ
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    calc |powerDensity κ A B τ| * weight N τ
        ≤ ((|A| + |B|) * |τ| ^ (κ - 1)) * weight N τ := mul_le_mul_of_nonneg_right h hw
      _ = (|A| + |B|) * (|τ| ^ (κ - 1) * weight N τ) := by ring

/-! ## The transform of the trial measure -/

/-- The generalised Cauchy–Stieltjes transform of the two-sided homogeneous datum.  The phase
factor `e^{-iπκ}` accompanies the positive half line only. -/
theorem cauchyStieltjes_powerMeasure {κ N A B : ℝ} (hκ : 0 < κ) (hκN : κ < N) (hA : 0 ≤ A)
    (hB : 0 ≤ B) {z : ℂ} (hz : 0 < z.im) :
    cauchyStieltjes N (powerMeasure κ A B) z
      = (eulerBeta κ (N - κ) : ℂ) *
          ((A : ℂ) + (B : ℂ) * Complex.exp (-((π : ℂ) * (κ : ℂ) * Complex.I))) *
          z ^ ((κ - N : ℝ) : ℂ) := by
  have hzim : z.im ≠ 0 := hz.ne'
  have hN : 0 ≤ N := (lt_trans hκ hκN).le
  have hint : Integrable (fun τ : ℝ =>
      powerDensity κ A B τ • (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)) :=
    (integrable_powerMeasure_iff hA hB).mp
      (integrable_cpow_sub hN (memM_powerMeasure hκ hκN hA hB) hzim)
  have hbase : cauchyStieltjes N (powerMeasure κ A B) z
      = ∫ τ : ℝ, powerDensity κ A B τ • (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ) := by
    rw [cauchyStieltjes, integral_powerMeasure hA hB]
  have hsplit : (∫ τ : ℝ, powerDensity κ A B τ • (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ))
      = (∫ τ in Iio (0 : ℝ), powerDensity κ A B τ • (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ))
        + ∫ τ in Ioi (0 : ℝ), powerDensity κ A B τ • (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ) := by
    rw [← integral_Ici_eq_integral_Ioi, ← compl_Iio,
      integral_add_compl measurableSet_Iio hint]
  have hleft : (∫ τ in Iio (0 : ℝ), powerDensity κ A B τ • (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ))
      = (A : ℂ) * ((eulerBeta κ (N - κ) : ℂ) * z ^ ((κ - N : ℝ) : ℂ)) := by
    have hcong : ∀ τ ∈ Iio (0 : ℝ),
        powerDensity κ A B τ • (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)
          = (A : ℂ) * ((((|τ| : ℝ) : ℂ)) ^ ((κ - 1 : ℝ) : ℂ) *
              (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)) := by
      intro τ hτ
      have hτ0 : τ < 0 := hτ
      have hpd : powerDensity κ A B τ = A * |τ| ^ (κ - 1) := by simp [powerDensity, hτ0]
      rw [hpd, Complex.real_smul]
      rw [show ((A * |τ| ^ (κ - 1) : ℝ) : ℂ)
          = (A : ℂ) * (((|τ| ^ (κ - 1) : ℝ)) : ℂ) from by push_cast; ring,
        Complex.ofReal_cpow (abs_nonneg τ)]
      ring
    rw [setIntegral_congr_fun measurableSet_Iio hcong, integral_const_mul,
      integral_Iio_abs_cpow_mul_sub_cpow hκ hκN hz]
  have hright : (∫ τ in Ioi (0 : ℝ), powerDensity κ A B τ • (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ))
      = (B : ℂ) * ((eulerBeta κ (N - κ) : ℂ) *
          Complex.exp (-((π : ℂ) * (κ : ℂ) * Complex.I)) * z ^ ((κ - N : ℝ) : ℂ)) := by
    have hcong : ∀ τ ∈ Ioi (0 : ℝ),
        powerDensity κ A B τ • (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)
          = (B : ℂ) * (((τ : ℝ) : ℂ) ^ ((κ - 1 : ℝ) : ℂ) *
              (z - (τ : ℂ)) ^ ((-N : ℝ) : ℂ)) := by
      intro τ hτ
      have hτ0 : 0 < τ := hτ
      have hne : ¬ (τ < 0) := by linarith
      have hpd : powerDensity κ A B τ = B * τ ^ (κ - 1) := by
        simp [powerDensity, hne, hτ0]
      rw [hpd, Complex.real_smul]
      rw [show ((B * τ ^ (κ - 1) : ℝ) : ℂ)
          = (B : ℂ) * (((τ ^ (κ - 1) : ℝ)) : ℂ) from by push_cast; ring,
        Complex.ofReal_cpow hτ0.le]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcong, integral_const_mul,
      integral_Ioi_cpow_mul_sub_cpow hκ hκN hz]
  rw [hbase, hsplit, hleft, hright]
  ring

/-! ## The trigonometric phase system -/

lemma exp_neg_pi_mul_I (c : ℝ) :
    Complex.exp (-((π : ℂ) * (c : ℂ) * Complex.I))
      = ((Real.cos (π * c) : ℝ) : ℂ) - ((Real.sin (π * c) : ℝ) : ℂ) * Complex.I := by
  have h : -((π : ℂ) * (c : ℂ) * Complex.I) = ((-(π * c) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg]
  push_cast
  ring

/-- **The phase identity behind the system `A sin(πκ) = C sin(πa)`, `B sin(πκ) = C sin(πb)`.**
It is `Real.sin_sub` in disguise: the imaginary parts agree trivially, and the real parts are
`sin(π(a+b)) cos(πb) - cos(π(a+b)) sin(πb) = sin(πa)`. -/
theorem sin_phase_identity (a b : ℝ) :
    ((Real.sin (π * a) : ℝ) : ℂ) + ((Real.sin (π * b) : ℝ) : ℂ) *
        Complex.exp (-((π : ℂ) * ((a + b : ℝ) : ℂ) * Complex.I))
      = ((Real.sin (π * (a + b)) : ℝ) : ℂ) *
          Complex.exp (-((π : ℂ) * (b : ℂ) * Complex.I)) := by
  have key : Real.sin (π * a)
      = Real.sin (π * (a + b)) * Real.cos (π * b)
        - Real.cos (π * (a + b)) * Real.sin (π * b) := by
    rw [← Real.sin_sub]
    congr 1
    ring
  rw [exp_neg_pi_mul_I (a + b), exp_neg_pi_mul_I b, key]
  push_cast
  ring

/-! ## The polynomial comparison -/

/-- A polynomial all of whose surviving monomials have degree `k` with `k + 1 < κ` is dominated at
infinity by `|τ|^{κ-1}`: there are `S ≥ 0` and `e < κ - 1` with `|P(τ)| ≤ S |τ|^e` for `|τ| ≥ 1`. -/
theorem exists_bound_of_degree {κ : ℝ} (P : Polynomial ℝ)
    (hdeg : ∀ k : ℕ, P.coeff k ≠ 0 → (k : ℝ) + 1 < κ) :
    ∃ S e : ℝ, 0 ≤ S ∧ e < κ - 1 ∧ ∀ τ : ℝ, 1 ≤ |τ| → |P.eval τ| ≤ S * |τ| ^ e := by
  by_cases hP : P = 0
  · refine ⟨0, κ - 2, le_rfl, by linarith, fun τ _ => ?_⟩
    simp [hP]
  · have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hd : (P.natDegree : ℝ) + 1 < κ := hdeg _ hlead
    refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k|, (P.natDegree : ℝ),
      Finset.sum_nonneg fun _ _ => abs_nonneg _, by linarith, fun τ hτ => ?_⟩
    have hτ0 : (0 : ℝ) < |τ| := lt_of_lt_of_le one_pos hτ
    have hpow : |τ| ^ ((P.natDegree : ℕ) : ℝ) = |τ| ^ (P.natDegree : ℕ) :=
      Real.rpow_natCast _ _
    rw [hpow, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hτ (by simpa using Finset.mem_range.mp hk))
      (abs_nonneg _)

lemma rpow_min_le {e : ℝ} {x y z : ℝ} (hy : 0 < y) (h1 : y ≤ x) (h2 : x ≤ z) :
    min (y ^ e) (z ^ e) ≤ x ^ e := by
  rcases le_or_gt 0 e with he | he
  · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow hy.le h1 he)
  · exact le_trans (min_le_right _ _)
      (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hy h1) h2 he.le)

/-! ## Additivity of the transform in the measure -/

lemma cauchyStieltjes_add_measure {N : ℝ} (hN : 0 ≤ N) {μ μ' : Measure ℝ} (h : MemM N μ)
    (h' : MemM N μ') {z : ℂ} (hz : z.im ≠ 0) :
    cauchyStieltjes N (μ + μ') z = cauchyStieltjes N μ z + cauchyStieltjes N μ' z :=
  integral_add_measure (integrable_cpow_sub hN h hz) (integrable_cpow_sub hN h' hz)

/-! ## The matching coefficients of the phase system -/

/-- The positive constant of the phase system,
`C = B(a, α₁-a) B(b, α₂-b) / B(a+b, α₁+α₂-a-b)`. -/
noncomputable def coefC (α₁ α₂ a b : ℝ) : ℝ :=
  eulerBeta a (α₁ - a) * eulerBeta b (α₂ - b) / eulerBeta (a + b) (α₁ + α₂ - (a + b))

/-- The coefficient on the **negative** half line, the side carrying the exponent `a`:
`A sin(πκ) = C sin(πa)` with `κ = a + b`. -/
noncomputable def coefA (α₁ α₂ a b : ℝ) : ℝ :=
  coefC α₁ α₂ a b * Real.sin (π * a) / Real.sin (π * (a + b))

/-- The coefficient on the **positive** half line: `B sin(πκ) = C sin(πb)` with `κ = a + b`. -/
noncomputable def coefB (α₁ α₂ a b : ℝ) : ℝ :=
  coefC α₁ α₂ a b * Real.sin (π * b) / Real.sin (π * (a + b))

theorem coefC_pos {α₁ α₂ a b : ℝ} (ha0 : 0 < a) (haα : a < α₁) (hb0 : 0 < b) (hbα : b < α₂) :
    0 < coefC α₁ α₂ a b :=
  div_pos (mul_pos (eulerBeta_pos ha0 (by linarith)) (eulerBeta_pos hb0 (by linarith)))
    (eulerBeta_pos (by linarith) (by linarith))

lemma phase_solve {c₁ c₂ c₃ S Sa Sb E Eb : ℂ} (hc₃ : c₃ ≠ 0) (hS : S ≠ 0)
    (hid : Sa + Sb * E = S * Eb) :
    c₃ * (c₁ * c₂ / c₃ * Sa / S + c₁ * c₂ / c₃ * Sb / S * E) = c₁ * c₂ * Eb := by
  field_simp
  linear_combination (c₁ * c₂) * hid

/-- **The phase system is solved by `coefA` and `coefB`.**  The displayed relations are
`A sin(πκ) = C sin(πa)` and `B sin(πκ) = C sin(πb)` with `C > 0` and `κ = a + b`. -/
theorem coef_phase_eq {α₁ α₂ a b : ℝ} (ha0 : 0 < a) (haα : a < α₁) (hb0 : 0 < b) (hbα : b < α₂)
    (hsin : Real.sin (π * (a + b)) ≠ 0) :
    ((eulerBeta (a + b) (α₁ + α₂ - (a + b)) : ℝ) : ℂ) *
        (((coefA α₁ α₂ a b : ℝ) : ℂ) + ((coefB α₁ α₂ a b : ℝ) : ℂ) *
          Complex.exp (-((π : ℂ) * ((a + b : ℝ) : ℂ) * Complex.I)))
      = ((eulerBeta a (α₁ - a) : ℝ) : ℂ) * ((eulerBeta b (α₂ - b) : ℝ) : ℂ) *
          Complex.exp (-((π : ℂ) * (b : ℂ) * Complex.I)) := by
  have h3 : (0 : ℝ) < eulerBeta (a + b) (α₁ + α₂ - (a + b)) :=
    eulerBeta_pos (by linarith) (by linarith)
  have h3' : ((eulerBeta (a + b) (α₁ + α₂ - (a + b)) : ℝ) : ℂ) ≠ 0 := by
    simpa using h3.ne'
  have hs : ((Real.sin (π * (a + b)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hA : ((coefA α₁ α₂ a b : ℝ) : ℂ)
      = ((eulerBeta a (α₁ - a) : ℝ) : ℂ) * ((eulerBeta b (α₂ - b) : ℝ) : ℂ)
          / ((eulerBeta (a + b) (α₁ + α₂ - (a + b)) : ℝ) : ℂ)
          * ((Real.sin (π * a) : ℝ) : ℂ) / ((Real.sin (π * (a + b)) : ℝ) : ℂ) := by
    unfold coefA coefC
    push_cast
    ring
  have hB : ((coefB α₁ α₂ a b : ℝ) : ℂ)
      = ((eulerBeta a (α₁ - a) : ℝ) : ℂ) * ((eulerBeta b (α₂ - b) : ℝ) : ℂ)
          / ((eulerBeta (a + b) (α₁ + α₂ - (a + b)) : ℝ) : ℂ)
          * ((Real.sin (π * b) : ℝ) : ℂ) / ((Real.sin (π * (a + b)) : ℝ) : ℂ) := by
    unfold coefB coefC
    push_cast
    ring
  rw [hA, hB]
  exact phase_solve h3' hs (sin_phase_identity a b)

/-! ## The distributional consequence of universality -/

/-- **The power-law witness, applied.**  If the pair `(α₁, α₂)` is universal and the real
coefficients `A, B` solve the phase system, then the signed homogeneous datum
`A |τ|^{κ-1} 1_{τ<0} + B τ^{κ-1} 1_{τ>0}` with `κ = a + b` differs from a positive measure by a
polynomial of degree `< α₁ + α₂ - 1`: there is such a polynomial `P` with

```
0 ≤ ∫ P(τ) φ(τ) dτ + ∫ (A |τ|^{κ-1} 1_{τ<0} + B τ^{κ-1} 1_{τ>0}) φ(τ) dτ
```

for every nonnegative test function `φ`. -/
theorem exists_poly_of_universal_aux {α₁ α₂ a b A B : ℝ}
    (ha0 : 0 < a) (haα : a < α₁) (hb0 : 0 < b) (hbα : b < α₂)
    (hAB : ((eulerBeta (a + b) (α₁ + α₂ - (a + b)) : ℝ) : ℂ) *
        ((A : ℂ) + (B : ℂ) * Complex.exp (-((π : ℂ) * ((a + b : ℝ) : ℂ) * Complex.I)))
      = ((eulerBeta a (α₁ - a) : ℝ) : ℂ) * ((eulerBeta b (α₂ - b) : ℝ) : ℂ) *
          Complex.exp (-((π : ℂ) * (b : ℂ) * Complex.I)))
    (hU : Universal α₁ α₂) :
    ∃ P : Polynomial ℝ, (∀ k : ℕ, α₁ + α₂ ≤ (k : ℝ) + 1 → P.coeff k = 0) ∧
      ∀ φ : ℝ → ℝ, IsTest φ → (∀ τ : ℝ, 0 ≤ φ τ) →
        Integrable (fun τ : ℝ => powerDensity (a + b) A B τ * φ τ) ∧
          0 ≤ (∫ τ : ℝ, Polynomial.eval τ P * φ τ)
            + ∫ τ : ℝ, powerDensity (a + b) A B τ * φ τ := by
  have hN0 : (0 : ℝ) < α₁ + α₂ := by linarith
  have hκ0 : (0 : ℝ) < a + b := by linarith
  have hκN : a + b < α₁ + α₂ := by linarith
  have hm₁ : MemM α₁ (powerMeasure a 1 0) := memM_powerMeasure ha0 haα zero_le_one le_rfl
  have hm₂ : MemM α₂ (powerMeasure b 0 1) := memM_powerMeasure hb0 hbα le_rfl zero_le_one
  obtain ⟨ν, hν, hprod⟩ := hU _ _ hm₁ hm₂
  have hMp : MemM (α₁ + α₂) (powerMeasure (a + b) (max A 0) (max B 0)) :=
    memM_powerMeasure hκ0 hκN (le_max_right _ _) (le_max_right _ _)
  have hMm : MemM (α₁ + α₂) (powerMeasure (a + b) (max (-A) 0) (max (-B) 0)) :=
    memM_powerMeasure hκ0 hκN (le_max_right _ _) (le_max_right _ _)
  have hσ₁ : MemM (α₁ + α₂) (ν + powerMeasure (a + b) (max (-A) 0) (max (-B) 0)) := by
    rw [MemM, integrable_add_measure]
    exact ⟨hν, hMm⟩
  have hupper : ∀ z : ℂ, 0 < z.im →
      cauchyStieltjes (α₁ + α₂) (ν + powerMeasure (a + b) (max (-A) 0) (max (-B) 0)) z
        = cauchyStieltjes (α₁ + α₂) (powerMeasure (a + b) (max A 0) (max B 0)) z := by
    intro z hz
    have hzim : z.im ≠ 0 := hz.ne'
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      simp at hz
    have hzpow : z ^ ((a - α₁ : ℝ) : ℂ) * z ^ ((b - α₂ : ℝ) : ℂ)
        = z ^ ((a + b - (α₁ + α₂) : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ hz0]
      congr 1
      push_cast
      ring
    have hprodval : cauchyStieltjes α₁ (powerMeasure a 1 0) z *
          cauchyStieltjes α₂ (powerMeasure b 0 1) z
        = ((eulerBeta a (α₁ - a) : ℝ) : ℂ) * ((eulerBeta b (α₂ - b) : ℝ) : ℂ) *
            Complex.exp (-((π : ℂ) * (b : ℂ) * Complex.I)) *
            z ^ ((a + b - (α₁ + α₂) : ℝ) : ℂ) := by
      rw [cauchyStieltjes_powerMeasure ha0 haα zero_le_one le_rfl hz,
        cauchyStieltjes_powerMeasure hb0 hbα le_rfl zero_le_one hz, ← hzpow]
      push_cast
      ring
    have e1 : ((max A 0 : ℝ) : ℂ) - ((max (-A) 0 : ℝ) : ℂ) = (A : ℂ) := by
      rw [← Complex.ofReal_sub, max_sub_max_neg]
    have e2 : ((max B 0 : ℝ) : ℂ) - ((max (-B) 0 : ℝ) : ℂ) = (B : ℂ) := by
      rw [← Complex.ofReal_sub, max_sub_max_neg]
    rw [cauchyStieltjes_add_measure hN0.le hν hMm hzim, ← hprod z hzim, hprodval,
      cauchyStieltjes_powerMeasure hκ0 hκN (le_max_right (-A) 0) (le_max_right (-B) 0) hz,
      cauchyStieltjes_powerMeasure hκ0 hκN (le_max_right A 0) (le_max_right B 0) hz]
    linear_combination (-(z ^ ((a + b - (α₁ + α₂) : ℝ) : ℂ))) * hAB
      + (-(((eulerBeta (a + b) (α₁ + α₂ - (a + b)) : ℝ) : ℂ) *
          z ^ ((a + b - (α₁ + α₂) : ℝ) : ℂ))) * e1
      + (-(((eulerBeta (a + b) (α₁ + α₂ - (a + b)) : ℝ) : ℂ) *
          Complex.exp (-((π : ℂ) * ((a + b : ℝ) : ℂ) * Complex.I)) *
          z ^ ((a + b - (α₁ + α₂) : ℝ) : ℂ))) * e2
  obtain ⟨P, hPdeg, hPtest⟩ := exists_polynomial_of_cauchyStieltjes_eq hN0 hσ₁ hMp
    (cauchyStieltjes_eq_of_eq_on_upper hupper)
  refine ⟨P, hPdeg, fun φ hφ hφ0 => ?_⟩
  have hlfν : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_of_memM hN0.le hν
  have hlfp : IsLocallyFiniteMeasure (powerMeasure (a + b) (max A 0) (max B 0)) :=
    isLocallyFiniteMeasure_of_memM hN0.le hMp
  have hlfm : IsLocallyFiniteMeasure (powerMeasure (a + b) (max (-A) 0) (max (-B) 0)) :=
    isLocallyFiniteMeasure_of_memM hN0.le hMm
  have hiν : Integrable φ ν := hφ.integrable ν
  have hip : Integrable φ (powerMeasure (a + b) (max A 0) (max B 0)) := hφ.integrable _
  have him : Integrable φ (powerMeasure (a + b) (max (-A) 0) (max (-B) 0)) := hφ.integrable _
  have hipd : Integrable (fun τ : ℝ => powerDensity (a + b) (max A 0) (max B 0) τ * φ τ) := by
    have h := (integrable_powerMeasure_iff (le_max_right A 0) (le_max_right B 0)).mp hip
    simpa only [smul_eq_mul] using h
  have himd :
      Integrable (fun τ : ℝ => powerDensity (a + b) (max (-A) 0) (max (-B) 0) τ * φ τ) := by
    have h := (integrable_powerMeasure_iff (le_max_right (-A) 0) (le_max_right (-B) 0)).mp him
    simpa only [smul_eq_mul] using h
  have hABd : Integrable (fun τ : ℝ => powerDensity (a + b) A B τ * φ τ) := by
    refine (hipd.sub himd).congr (Eventually.of_forall fun τ => ?_)
    show powerDensity (a + b) (max A 0) (max B 0) τ * φ τ
        - powerDensity (a + b) (max (-A) 0) (max (-B) 0) τ * φ τ
      = powerDensity (a + b) A B τ * φ τ
    rw [← sub_mul, powerDensity_sub]
  have hsplit : (∫ τ : ℝ, powerDensity (a + b) (max A 0) (max B 0) τ * φ τ)
      - ∫ τ : ℝ, powerDensity (a + b) (max (-A) 0) (max (-B) 0) τ * φ τ
      = ∫ τ : ℝ, powerDensity (a + b) A B τ * φ τ := by
    rw [← integral_sub hipd himd]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    show powerDensity (a + b) (max A 0) (max B 0) τ * φ τ
        - powerDensity (a + b) (max (-A) 0) (max (-B) 0) τ * φ τ
      = powerDensity (a + b) A B τ * φ τ
    rw [← sub_mul, powerDensity_sub]
  have hkey := hPtest φ hφ
  rw [integral_add_measure hiν him,
    integral_powerMeasure (κ := a + b) (A := max (-A) 0) (B := max (-B) 0)
      (le_max_right (-A) 0) (le_max_right (-B) 0) φ,
    integral_powerMeasure (κ := a + b) (A := max A 0) (B := max B 0)
      (le_max_right A 0) (le_max_right B 0) φ] at hkey
  simp only [smul_eq_mul] at hkey
  have hν0 : 0 ≤ ∫ τ : ℝ, φ τ ∂ν := integral_nonneg fun τ => hφ0 τ
  exact ⟨hABd, by linarith⟩

/-! ## Reading off the sign -/

/-- **A negative coefficient on the negative half line is impossible.**  If `A < 0` and every
monomial surviving in `P` has degree `k` with `k + 1 < κ`, then `P + A |τ|^{κ-1}` is strictly
negative on a whole interval `[-2λ, -λ]` far out, and a bump supported there contradicts the
nonnegativity. -/
theorem false_of_coefA_neg {κ A B : ℝ} (hA : A < 0) (P : Polynomial ℝ)
    (hdeg : ∀ k : ℕ, P.coeff k ≠ 0 → (k : ℝ) + 1 < κ)
    (hpos : ∀ φ : ℝ → ℝ, IsTest φ → (∀ τ : ℝ, 0 ≤ φ τ) →
      Integrable (fun τ : ℝ => powerDensity κ A B τ * φ τ) ∧
        0 ≤ (∫ τ : ℝ, Polynomial.eval τ P * φ τ)
          + ∫ τ : ℝ, powerDensity κ A B τ * φ τ) : False := by
  obtain ⟨S, e, hS, he, hPb⟩ := exists_bound_of_degree P hdeg
  have hA2 : (0 : ℝ) < -A / 2 := by linarith
  have htend : Tendsto (fun l : ℝ => S * l ^ (e - (κ - 1))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun l : ℝ => l ^ (-((κ - 1) - e))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h1 := h0.const_mul S
    simp only [mul_zero] at h1
    simpa only [show -((κ - 1) - e) = e - (κ - 1) from by ring] using h1
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℝ, 1 ≤ l ∧ S * l ^ (e - (κ - 1)) ≤ -A / 2 := by
    have hev : ∀ᶠ l : ℝ in atTop, S * l ^ (e - (κ - 1)) < -A / 2 :=
      htend.eventually (gt_mem_nhds hA2)
    obtain ⟨l, hl⟩ := ((eventually_ge_atTop (1 : ℝ)).and hev).exists
    exact ⟨l, hl.1, hl.2.le⟩
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le one_pos hl1
  obtain ⟨c, hc0, hbound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ τ : ℝ, τ ∈ Icc (-(2 * l)) (-l) →
      Polynomial.eval τ P + powerDensity κ A B τ ≤ -c := by
    have hρ0 : 0 < min (l ^ (κ - 1)) ((2 * l) ^ (κ - 1)) :=
      lt_min (Real.rpow_pos_of_pos hl0 _) (Real.rpow_pos_of_pos (by linarith) _)
    refine ⟨-(min (l ^ (κ - 1)) ((2 * l) ^ (κ - 1)) * (A / 2)), by nlinarith, fun τ hτ => ?_⟩
    have hτneg : τ < 0 := by have := hτ.2; linarith
    have habs : |τ| = -τ := abs_of_neg hτneg
    have habs1 : l ≤ |τ| := by rw [habs]; linarith [hτ.2]
    have habs2 : |τ| ≤ 2 * l := by rw [habs]; linarith [hτ.1]
    have habs0 : (0 : ℝ) < |τ| := lt_of_lt_of_le hl0 habs1
    have hone : (1 : ℝ) ≤ |τ| := le_trans hl1 habs1
    have hpd : powerDensity κ A B τ = A * |τ| ^ (κ - 1) := by simp [powerDensity, hτneg]
    have hrp : (0 : ℝ) ≤ |τ| ^ (κ - 1) := Real.rpow_nonneg (abs_nonneg τ) _
    have hsplit : |τ| ^ e = |τ| ^ (κ - 1) * |τ| ^ (e - (κ - 1)) := by
      rw [← Real.rpow_add habs0]
      congr 1
      ring
    have hmono : |τ| ^ (e - (κ - 1)) ≤ l ^ (e - (κ - 1)) :=
      Real.rpow_le_rpow_of_nonpos hl0 habs1 (by linarith)
    have hPle : Polynomial.eval τ P ≤ |τ| ^ (κ - 1) * (-A / 2) := by
      have h1 : Polynomial.eval τ P ≤ S * |τ| ^ e := le_trans (le_abs_self _) (hPb τ hone)
      refine le_trans h1 ?_
      rw [hsplit, show S * (|τ| ^ (κ - 1) * |τ| ^ (e - (κ - 1)))
          = |τ| ^ (κ - 1) * (S * |τ| ^ (e - (κ - 1))) from by ring]
      exact mul_le_mul_of_nonneg_left
        (le_trans (mul_le_mul_of_nonneg_left hmono hS) hl2) hrp
    have hfin : |τ| ^ (κ - 1) * (A / 2)
        ≤ min (l ^ (κ - 1)) ((2 * l) ^ (κ - 1)) * (A / 2) :=
      mul_le_mul_of_nonpos_right (rpow_min_le hl0 habs1 habs2) (by linarith)
    rw [hpd]
    linarith
  obtain ⟨g, hgOut⟩ : ∃ g : ContDiffBump (-(3 * l) / 2), g.rOut = l / 2 :=
    ⟨⟨l / 4, l / 2, by linarith, by linarith⟩, rfl⟩
  have hφtest : IsTest (g.normed volume) :=
    ⟨ContDiffBump.contDiff_normed g (n := ⊤), ContDiffBump.hasCompactSupport_normed g⟩
  have hφnn : ∀ τ : ℝ, 0 ≤ (g.normed volume) τ := fun τ => g.nonneg_normed τ
  have hφint : (∫ τ : ℝ, (g.normed volume) τ) = 1 := g.integral_normed
  have hφsupp : ∀ τ : ℝ, (g.normed volume) τ ≠ 0 → τ ∈ Icc (-(2 * l)) (-l) := by
    intro τ hτ
    have hmem : τ ∈ tsupport (g.normed volume) := subset_tsupport _ (by simpa using hτ)
    rw [ContDiffBump.tsupport_normed_eq, hgOut, Real.closedBall_eq_Icc] at hmem
    exact ⟨by have := hmem.1; linarith, by have := hmem.2; linarith⟩
  have hptwise : ∀ τ : ℝ,
      (Polynomial.eval τ P + powerDensity κ A B τ) * (g.normed volume) τ
        ≤ (-c) * (g.normed volume) τ := by
    intro τ
    by_cases hz : (g.normed volume) τ = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (hbound τ (hφsupp τ hz)) (hφnn τ)
  obtain ⟨hintd, hnn⟩ := hpos _ hφtest hφnn
  have hint1 : Integrable (fun τ : ℝ => Polynomial.eval τ P * (g.normed volume) τ) :=
    ((P.continuous).mul hφtest.continuous).integrable_of_hasCompactSupport
      (hφtest.hasCompactSupport.mul_left)
  have hsum : Integrable
      (fun τ : ℝ => (Polynomial.eval τ P + powerDensity κ A B τ) * (g.normed volume) τ) := by
    refine (hint1.add hintd).congr (Eventually.of_forall fun τ => ?_)
    show Polynomial.eval τ P * (g.normed volume) τ
        + powerDensity κ A B τ * (g.normed volume) τ
      = (Polynomial.eval τ P + powerDensity κ A B τ) * (g.normed volume) τ
    ring
  have hmono2 := integral_mono hsum ((hφtest.integrable volume).const_mul (-c)) hptwise
  rw [integral_const_mul, hφint, mul_one] at hmono2
  have hadd : (∫ τ : ℝ, (Polynomial.eval τ P + powerDensity κ A B τ) * (g.normed volume) τ)
      = (∫ τ : ℝ, Polynomial.eval τ P * (g.normed volume) τ)
        + ∫ τ : ℝ, powerDensity κ A B τ * (g.normed volume) τ := by
    rw [← integral_add hint1 hintd]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    ring
  rw [hadd] at hmono2
  linarith

/-! ## The power-law test obstructs every non-corner pair above the critical line -/

/-- **A universal pair is not obstructed by the power-law test.** -/
theorem powerLawSafe_of_universal {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hU : Universal α₁ α₂) : PowerLawSafe α₁ α₂ := by
  have key : ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ → Universal β₁ β₂ →
      ∀ a b : ℝ, 0 < a → a < β₁ → 0 < b → b < β₂ →
        ((⌈β₁ + β₂ - 1⌉ : ℤ) : ℝ) < a + b →
        0 ≤ Real.sin (π * a) * Real.sin (π * (a + b)) := by
    intro β₁ β₂ hβ₁ hβ₂ hUβ a b ha0 haα hb0 hbα hceil
    by_contra hcon
    rw [not_le] at hcon
    have hsin : Real.sin (π * (a + b)) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hcon
      exact absurd hcon (lt_irrefl 0)
    have hsq : (0 : ℝ) < Real.sin (π * (a + b)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hsin))
    have hq : Real.sin (π * a) / Real.sin (π * (a + b)) < 0 := by
      have hrw : Real.sin (π * a) / Real.sin (π * (a + b))
          = Real.sin (π * a) * Real.sin (π * (a + b)) / Real.sin (π * (a + b)) ^ 2 := by
        field_simp
      rw [hrw]
      exact div_neg_of_neg_of_pos hcon hsq
    have hAneg : coefA β₁ β₂ a b < 0 := by
      have hrw : coefC β₁ β₂ a b * Real.sin (π * a) / Real.sin (π * (a + b))
          = coefC β₁ β₂ a b * (Real.sin (π * a) / Real.sin (π * (a + b))) := by ring
      rw [coefA, hrw]
      exact mul_neg_of_pos_of_neg (coefC_pos ha0 haα hb0 hbα) hq
    obtain ⟨P, hPdeg, hPtest⟩ := exists_poly_of_universal_aux ha0 haα hb0 hbα
      (coef_phase_eq ha0 haα hb0 hbα hsin) hUβ
    refine false_of_coefA_neg (κ := a + b) (B := coefB β₁ β₂ a b) hAneg P ?_ hPtest
    intro k hk
    have hkN : (k : ℝ) + 1 < β₁ + β₂ := by
      by_contra hcon2
      exact hk (hPdeg k (not_lt.mp hcon2))
    have h2 : (k : ℝ) < ((⌈β₁ + β₂ - 1⌉ : ℤ) : ℝ) :=
      lt_of_lt_of_le (by linarith) (Int.le_ceil _)
    have h3 : (k : ℤ) < ⌈β₁ + β₂ - 1⌉ := by exact_mod_cast h2
    have h5 : ((k : ℝ)) + 1 ≤ ((⌈β₁ + β₂ - 1⌉ : ℤ) : ℝ) := by exact_mod_cast h3
    linarith
  intro a b ha0 haα hb0 hbα hceil
  refine ⟨key α₁ α₂ h₁ h₂ hU a b ha0 haα hb0 hbα hceil, ?_⟩
  have hceil' : ((⌈α₂ + α₁ - 1⌉ : ℤ) : ℝ) < b + a := by
    rw [add_comm α₂ α₁, add_comm b a]
    exact hceil
  have h := key α₂ α₁ h₂ h₁ hU.swap b a hb0 hbα ha0 haα hceil'
  rwa [add_comm b a] at h

/-- **Exclusion of every pair above the critical line outside the corner triangles.**  A universal
pair of positive orders either satisfies `α₁ + α₂ ≤ 1` or lies in one of the corner triangles
`2m_j - 1 < α_j ≤ 2m_j`, `(2m₁ - α₁) + (2m₂ - α₂) < 1` attached to the even lattice. -/
theorem sum_le_one_or_corner_of_universal {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hU : Universal α₁ α₂) :
    α₁ + α₂ ≤ 1 ∨ ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 2 * (m₁ : ℝ) - 1 < α₁ ∧ α₁ ≤ 2 * (m₁ : ℝ) ∧
      2 * (m₂ : ℝ) - 1 < α₂ ∧ α₂ ≤ 2 * (m₂ : ℝ) ∧
      (2 * (m₁ : ℝ) - α₁) + (2 * (m₂ : ℝ) - α₂) < 1 :=
  (powerLawSafe_iff h₁ h₂).mp (powerLawSafe_of_universal h₁ h₂ hU)

end CauchyStieltjesUniversalPairs.PowerLawExclusion
