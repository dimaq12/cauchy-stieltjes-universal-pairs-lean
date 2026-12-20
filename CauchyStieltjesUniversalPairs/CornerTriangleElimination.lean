/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.PowerLawExclusion

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Elimination of the corner triangles

`PowerLawExclusion` leaves exactly two regions standing: the closed region `α₁ + α₂ ≤ 1`, and the
**corner triangles**

```
α₁ = 2m₁ - δ₁,  α₂ = 2m₂ - δ₂,   m₁, m₂ ≥ 1,  δ₁, δ₂ ≥ 0,  δ₁ + δ₂ < 1,
```

whose common corner `δ₁ = δ₂ = 0` is the even lattice `(2ℕ₊)²`, where positivity does hold
(`EvenLatticePositivity`).  This module eliminates every corner triangle except that corner, i.e.
every pair with `δ₁ + δ₂ > 0`.

## The shape of the argument

By the reflection `t ↦ -t` the two orders may be exchanged (`Universal.swap`), so one may assume
`δ₁ > 0`.  Fix `D = 2m₁ + 2m₂ - 2`, an even number, which is exactly the largest degree of a
polynomial annihilated by `C_{α₁+α₂}`: `deg P < α₁ + α₂ - 1 = 2(m₁+m₂) - 1 - (δ₁+δ₂)` and
`δ₁ + δ₂ < 1` give `deg P ≤ D`.

The witness is built from the homogeneous datum `|s|^{a-1} 1_{s<0} ds` on the left and the
**bi-infinite lacunary superposition** `μ₂ = ∑_{k ∈ ℤ} λ₀^{kb} δ_{λ₀^k}` on the right, with
exponents in the window

```
⌈α₁ + α₂ - 1⌉ = 2(m₁+m₂) - 1 < a + b < α₁ + α₂,
```

non-empty precisely because `δ₁ + δ₂ < 1`.  The representing datum is then the `λ₀`-homogeneous
superposition

```
f(τ) = ∑_{k ∈ ℤ} λ₀^{k(a+b-1)} G_a(λ₀^{-k} τ),      f(λ₀ τ) = λ₀^{a+b-1} f(τ),
```

of the **`D`-th order Taylor-subtracted one-atom kernel** `G_a`, the Taylor subtraction at the
origin being what makes both tails of the bi-infinite sum converge: `G_a(x) = O(|x|^θ)` at `0`
with `θ = a + α₂ - 1 ∈ (D, D+1)`, and `O(|x|^D)` at infinity, against the two geometric rates
`λ₀^{k(a+b-1)}`, both exponents being
negative exactly on the above window.  The sign comes from the residue at `a ↑ α₁`,

```
lim_{a ↑ α₁} B(α₁, α₂) (α₁ - a) G_a(1) = - C(α₁ - 2, D),
```

whose right-hand side is **strictly negative when `0 < δ₁ < 1` and vanishes when `δ₁ = 0`** —
`SignClassification.gbinom_corner_pos` and `SignClassification.gbinom_corner_eq_zero`.  The
vanishing on the even lattice is not a defect of the method but the reason the even lattice
survives, and it is why the reduction to `δ₁ > 0` by the reflection is necessary rather than
cosmetic.  The bridge from the residue to a negative value of the witness is
`eventually_neg_of_residue` below.

## Structure of the module

This module defines the witness interface `CornerWitness` and proves unconditionally every step from
`CornerWitness` to the failure of universality, together with the residue-to-sign lemma used to
construct the witness:

* `false_of_lacunary_homogeneous` — a `λ₀`-homogeneous datum of degree `κ - 1 > deg P` which is
  negative at `1` cannot be nonnegative after adding a polynomial `P`: evaluate along `λ₀^n` and
  divide by `λ₀^{n(κ-1)}`.
* `nonneg_of_weak_nonneg` — a function continuous on `(0,∞)` which integrates nonnegatively
  against every nonnegative test function supported in `(0,∞)` is pointwise nonnegative there.
* `not_universal_of_cornerWitness` — from `CornerWitness` to `¬ Universal`: the signed datum `f` is
  split into `f⁺ - f⁻`, both of the class `M⁺_{α₁+α₂}(ℝ)`, compared with the hypothetical
  representing measure by the unconditional Stieltjes–Perron uniqueness theorem
  `FractionalReduction.exists_polynomial_of_cauchyStieltjes_eq`, and the resulting polynomial is
  eliminated by the two lemmas above.
* `eventually_neg_of_residue` — the corner residue, with the strict positivity of the corner
  coefficient, forces `G_a(1) < 0` for `a` close enough to `α₁`.

The witness predicate `CornerWitness` itself is discharged unconditionally on every corner triangle
off the even lattice by `CornerWitnessConstruction.cornerWitness_of_corner`.
-/

namespace CauchyStieltjesUniversalPairs.CornerTriangleElimination

open Real MeasureTheory Set Filter Topology

open CauchyStieltjesUniversalPairs.SignClassification

open CauchyStieltjesUniversalPairs.BetaKernel

open CauchyStieltjesUniversalPairs.PositivityBelowOne

open CauchyStieltjesUniversalPairs.UniquenessModuloPolynomials

open CauchyStieltjesUniversalPairs.FractionalReduction

open CauchyStieltjesUniversalPairs.PowerLawExclusion

/-! ## The corner coefficient -/

/-- The **corner coefficient** of the pair `(α₁, α₂) = (2m₁ - δ₁, 2m₂ - δ₂)`: the generalised
binomial coefficient `C(α₁ - 2, D)` with `D = 2m₁ + 2m₂ - 2`.  It is the value of the alternating
sum `∑_{j ≤ D} (-1)^j C(α₁ - 1, j)` (`SignClassification.gbinom_alt_sum`), and it is the
combinatorial content of the residue of the Taylor-subtracted one-atom kernel at `a ↑ α₁`. -/
noncomputable def cornerCoefficient (α₁ : ℝ) (m₁ m₂ : ℕ) : ℝ :=
  gbinom (α₁ - 2) (2 * m₁ + 2 * m₂ - 2)

/-- **Strict positivity of the corner coefficient just off the even lattice.** -/
theorem cornerCoefficient_pos {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {δ₁ : ℝ}
    (h₀ : 0 < δ₁) (h₁ : δ₁ < 1) :
    0 < cornerCoefficient (2 * (m₁ : ℝ) - δ₁) m₁ m₂ := by
  rw [cornerCoefficient]
  exact gbinom_corner_pos hm₁ hm₂ h₀ h₁

/-- **Vanishing of the corner coefficient on the even lattice.**  This is why the even lattice is
not eliminated, and why the reduction to `δ₁ > 0` by the reflection `t ↦ -t` is necessary. -/
theorem cornerCoefficient_eq_zero {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    cornerCoefficient (2 * (m₁ : ℝ)) m₁ m₂ = 0 := by
  rw [cornerCoefficient]
  exact gbinom_corner_eq_zero hm₁ hm₂

/-- **From the corner residue to a negative value.**  If `(α₁ - a) G a` converges to `-c` with
`c > 0` as `a ↑ α₁` — the corner residue, `c` being the corner coefficient divided by
`B(α₁, α₂)` — then `G a < 0` for all `a` close enough to `α₁` from below. -/
theorem eventually_neg_of_residue {α₁ c : ℝ} {G : ℝ → ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun a : ℝ => (α₁ - a) * G a) (nhdsWithin α₁ (Iio α₁)) (𝓝 (-c))) :
    ∀ᶠ a in nhdsWithin α₁ (Iio α₁), G a < 0 := by
  have hev : ∀ᶠ a in nhdsWithin α₁ (Iio α₁), (α₁ - a) * G a < -(c / 2) :=
    hlim.eventually (gt_mem_nhds (by linarith))
  have hmem : ∀ᶠ a in nhdsWithin α₁ (Iio α₁), a < α₁ := eventually_mem_nhdsWithin
  filter_upwards [hev, hmem] with a ha hlt
  by_contra hcon
  rw [not_lt] at hcon
  have hpos : 0 < α₁ - a := by linarith
  nlinarith

/-! ## Measures given by a signed density -/

/-- The measure with density `f` with respect to Lebesgue measure. -/
noncomputable def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun τ => ENNReal.ofReal (f τ))

lemma integral_densityMeasure {f : ℝ → ℝ} (hf : Measurable f) (hnn : ∀ τ : ℝ, 0 ≤ f τ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ τ, g τ ∂(densityMeasure f) = ∫ τ : ℝ, f τ • g τ := by
  rw [densityMeasure,
    show (fun τ : ℝ => ENNReal.ofReal (f τ))
        = (fun τ : ℝ => (((f τ).toNNReal : NNReal) : ENNReal)) from rfl,
    integral_withDensity_eq_integral_smul hf.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only [NNReal.smul_def]
  rw [Real.coe_toNNReal _ (hnn τ)]

lemma integrable_densityMeasure_iff {f : ℝ → ℝ} (hf : Measurable f) (hnn : ∀ τ : ℝ, 0 ≤ f τ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable g (densityMeasure f) ↔ Integrable (fun τ : ℝ => f τ • g τ) := by
  rw [densityMeasure,
    show (fun τ : ℝ => ENNReal.ofReal (f τ))
        = (fun τ : ℝ => (((f τ).toNNReal : NNReal) : ENNReal)) from rfl,
    integrable_withDensity_iff_integrable_smul hf.real_toNNReal]
  refine integrable_congr (Eventually.of_forall fun τ => ?_)
  simp only [NNReal.smul_def]
  rw [Real.coe_toNNReal _ (hnn τ)]

lemma memM_densityMeasure {N : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hnn : ∀ τ : ℝ, 0 ≤ f τ)
    (hint : Integrable (fun τ : ℝ => |f τ| * weight N τ)) : MemM N (densityMeasure f) := by
  rw [MemM, integrable_densityMeasure_iff hf hnn]
  refine hint.mono' ?_ (Eventually.of_forall fun τ => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    simp only [smul_eq_mul]
    exact hf.mul (continuous_weight N).measurable
  · have hw : (0 : ℝ) ≤ weight N τ := weight_nonneg N τ
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]

/-! ## A homogeneous datum negative at one -/

/-- **A `λ₀`-homogeneous datum negative at `1` is not nonnegative modulo polynomials.**  If
`f(λ₀ τ) = λ₀^{κ-1} f(τ)` for one `λ₀ > 1`, `f 1 < 0`, and every monomial surviving in `P` has
degree `k` with `k + 1 < κ`, then `f + P` takes a negative value on `(0, ∞)`. -/
theorem false_of_lacunary_homogeneous {κ l₀ : ℝ} (hl₀ : 1 < l₀) {f : ℝ → ℝ}
    (hhom : ∀ τ : ℝ, 0 < τ → f (l₀ * τ) = l₀ ^ (κ - 1) * f τ) (hneg : f 1 < 0)
    (P : Polynomial ℝ) (hdeg : ∀ k : ℕ, P.coeff k ≠ 0 → (k : ℝ) + 1 < κ)
    (hpos : ∀ τ : ℝ, 0 < τ → 0 ≤ f τ + Polynomial.eval τ P) : False := by
  have hl₀0 : (0 : ℝ) < l₀ := by linarith
  obtain ⟨S, e, hS, he, hPb⟩ := exists_bound_of_degree P hdeg
  have hpowrw : ∀ (r : ℝ) (n : ℕ), (l₀ ^ r) ^ n = (l₀ ^ n : ℝ) ^ r := by
    intro r n
    rw [← Real.rpow_natCast (l₀ ^ r) n, ← Real.rpow_mul hl₀0.le, mul_comm,
      Real.rpow_mul hl₀0.le, Real.rpow_natCast]
  have hiter : ∀ n : ℕ, f (l₀ ^ n) = (l₀ ^ (κ - 1)) ^ n * f 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos' : (0 : ℝ) < l₀ ^ n := pow_pos hl₀0 n
      have hre : (l₀ : ℝ) ^ (n + 1) = l₀ * l₀ ^ n := by ring
      rw [hre, hhom _ hpos', ih]
      ring
  have hq0 : (0 : ℝ) ≤ l₀ ^ (e - (κ - 1)) := Real.rpow_nonneg hl₀0.le _
  have hq1 : l₀ ^ (e - (κ - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hl₀ (by linarith)
  have htend : Tendsto (fun n : ℕ => S * (l₀ ^ (e - (κ - 1))) ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul S
    simpa using h
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < -f 1))).exists
  have hLpos : (0 : ℝ) < l₀ ^ n := pow_pos hl₀0 n
  have hLone : (1 : ℝ) ≤ l₀ ^ n := one_le_pow₀ hl₀.le
  have hLabs : |(l₀ : ℝ) ^ n| = l₀ ^ n := abs_of_pos hLpos
  have hkey := hpos (l₀ ^ n) hLpos
  rw [hiter n, hpowrw (κ - 1) n] at hkey
  have hPbound : Polynomial.eval ((l₀ : ℝ) ^ n) P ≤ S * (l₀ ^ n : ℝ) ^ e := by
    have h := hPb (l₀ ^ n) (by rw [hLabs]; exact hLone)
    rw [hLabs] at h
    exact le_trans (le_abs_self _) h
  have hsplit : ((l₀ : ℝ) ^ n) ^ e
      = ((l₀ : ℝ) ^ n) ^ (κ - 1) * ((l₀ : ℝ) ^ n) ^ (e - (κ - 1)) := by
    rw [← Real.rpow_add hLpos]
    congr 1
    ring
  have hrpos : (0 : ℝ) < ((l₀ : ℝ) ^ n) ^ (κ - 1) := Real.rpow_pos_of_pos hLpos _
  have hfinal : 0 ≤ ((l₀ : ℝ) ^ n) ^ (κ - 1) * (f 1 + S * (l₀ ^ n : ℝ) ^ (e - (κ - 1))) := by
    nlinarith [hkey, hPbound, hsplit]
  have hbracket : 0 ≤ f 1 + S * (l₀ ^ n : ℝ) ^ (e - (κ - 1)) :=
    nonneg_of_mul_nonneg_right hfinal hrpos
  rw [← hpowrw (e - (κ - 1)) n] at hbracket
  linarith

/-! ## From weak to pointwise nonnegativity -/

/-- **A continuous function that integrates nonnegatively against every nonnegative test function
supported in `(0, ∞)` is nonnegative there.** -/
theorem nonneg_of_weak_nonneg {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (hint : ∀ φ : ℝ → ℝ, IsTest φ → (∀ τ : ℝ, 0 ≤ φ τ) → (∀ τ : ℝ, φ τ ≠ 0 → 0 < τ) →
      Integrable (fun τ : ℝ => g τ * φ τ) ∧ 0 ≤ ∫ τ : ℝ, g τ * φ τ) :
    ∀ τ : ℝ, 0 < τ → 0 ≤ g τ := by
  intro τ₀ hτ₀
  by_contra hcon
  rw [not_le] at hcon
  have hcont : ContinuousAt g τ₀ :=
    (hg.continuousAt (Ioi_mem_nhds hτ₀))
  have hev : ∀ᶠ τ in 𝓝 τ₀, g τ < g τ₀ / 2 :=
    hcont.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨r, hr0, hrε, hrτ⟩ : ∃ r : ℝ, 0 < r ∧ r < ε ∧ r < τ₀ :=
    ⟨min (ε / 2) (τ₀ / 2), by positivity, by
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith), by
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  obtain ⟨q, hqOut⟩ : ∃ q : ContDiffBump τ₀, q.rOut = r :=
    ⟨⟨r / 2, r, by linarith, by linarith⟩, rfl⟩
  have hφtest : IsTest (q.normed volume) :=
    ⟨ContDiffBump.contDiff_normed q (n := ⊤), ContDiffBump.hasCompactSupport_normed q⟩
  have hφnn : ∀ τ : ℝ, 0 ≤ (q.normed volume) τ := fun τ => q.nonneg_normed τ
  have hφint : (∫ τ : ℝ, (q.normed volume) τ) = 1 := q.integral_normed
  have hφsupp : ∀ τ : ℝ, (q.normed volume) τ ≠ 0 → τ ∈ Icc (τ₀ - r) (τ₀ + r) := by
    intro τ hτ
    have hmem : τ ∈ tsupport (q.normed volume) := subset_tsupport _ (by simpa using hτ)
    rwa [ContDiffBump.tsupport_normed_eq, hqOut, Real.closedBall_eq_Icc] at hmem
  have hφpos : ∀ τ : ℝ, (q.normed volume) τ ≠ 0 → 0 < τ := by
    intro τ hτ
    have := (hφsupp τ hτ).1
    linarith
  have hptwise : ∀ τ : ℝ,
      g τ * (q.normed volume) τ ≤ (g τ₀ / 2) * (q.normed volume) τ := by
    intro τ
    by_cases hz : (q.normed volume) τ = 0
    · simp [hz]
    · refine mul_le_mul_of_nonneg_right ?_ (hφnn τ)
      have hmem := hφsupp τ hz
      have hdist : dist τ τ₀ < ε := by
        rw [Real.dist_eq]
        rw [abs_lt]
        exact ⟨by have := hmem.1; linarith, by have := hmem.2; linarith⟩
      exact (hball hdist).le
  obtain ⟨hintg, hnn⟩ := hint _ hφtest hφnn hφpos
  have hmono := integral_mono hintg ((hφtest.integrable volume).const_mul (g τ₀ / 2)) hptwise
  rw [integral_const_mul, hφint, mul_one] at hmono
  linarith

/-! ## The corner witness -/

/-- **The lacunary corner witness predicate.**

`CornerWitness α₁ α₂` asserts the existence of the lacunary witness datum for the pair
`(α₁, α₂)`: exponents `0 < a < α₁`, `0 < b < α₂` in the window `⌈α₁+α₂-1⌉ < a + b`, a lacunary
ratio `λ₀ > 1`, measures `μ₁ ∈ M⁺_{α₁}(ℝ)`, `μ₂ ∈ M⁺_{α₂}(ℝ)` and a measurable datum
`f : ℝ → ℝ`, continuous on `(0, ∞)`, which

* is `λ₀`-homogeneous of degree `a + b - 1`, i.e. `f(λ₀ τ) = λ₀^{a+b-1} f(τ)` for `τ > 0`;
* is **negative at `1`**;
* lies in `L¹((1+|τ|)^{-(α₁+α₂)} dτ)` in absolute value;
* represents the product of the two transforms:
  `C_{α₁}[μ₁](z) C_{α₂}[μ₂](z) = ∫ f(τ) (z-τ)^{-(α₁+α₂)} dτ` off the real axis.

This is exactly the output of the construction sketched in the module docstring: `μ₁` is the
homogeneous datum `|s|^{a-1} 1_{s<0} ds`, `μ₂ = ∑_{k ∈ ℤ} λ₀^{kb} δ_{λ₀^k}` is the bi-infinite
lacunary superposition, and `f` is the superposition of the `D`-th order Taylor-subtracted
one-atom kernel, whose negativity at `1` comes from the corner residue
`lim_{a↑α₁} B(α₁,α₂)(α₁-a) G_a(1) = -C(α₁-2, D) < 0` of `cornerCoefficient_pos` through
`eventually_neg_of_residue`.

It is constructed unconditionally on every corner triangle with `δ₁ > 0` in
`CornerWitnessConstruction.cornerWitness_of_corner`, and everything downstream of the witness is
proved unconditionally in `not_universal_of_cornerWitness` below. -/
def CornerWitness (α₁ α₂ : ℝ) : Prop :=
  ∃ (a b l₀ : ℝ) (μ₁ μ₂ : Measure ℝ) (f : ℝ → ℝ),
    0 < a ∧ a < α₁ ∧ 0 < b ∧ b < α₂ ∧ 1 < l₀ ∧
      ((⌈α₁ + α₂ - 1⌉ : ℤ) : ℝ) < a + b ∧
      MemM α₁ μ₁ ∧ MemM α₂ μ₂ ∧
      Measurable f ∧ ContinuousOn f (Ioi 0) ∧
      (∀ τ : ℝ, 0 < τ → f (l₀ * τ) = l₀ ^ (a + b - 1) * f τ) ∧
      f 1 < 0 ∧
      Integrable (fun τ : ℝ => |f τ| * weight (α₁ + α₂) τ) ∧
      (∀ z : ℂ, z.im ≠ 0 →
        cauchyStieltjes α₁ μ₁ z * cauchyStieltjes α₂ μ₂ z
          = ∫ τ : ℝ, (f τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ))

/-- **The corner witness kills universality.** -/
theorem not_universal_of_cornerWitness {α₁ α₂ : ℝ} (hw : CornerWitness α₁ α₂) :
    ¬ Universal α₁ α₂ := by
  obtain ⟨a, b, l₀, μ₁, μ₂, f, ha0, haα, hb0, hbα, hl₀, hceil, hm₁, hm₂, hfmeas, hfcont,
    hhom, hneg, hfint, hrep⟩ := hw
  intro hU
  have hN0 : (0 : ℝ) < α₁ + α₂ := by linarith
  -- the positive and negative parts of the witness datum
  have hmeasp : Measurable fun τ : ℝ => max (f τ) 0 := hfmeas.max measurable_const
  have hmeasm : Measurable fun τ : ℝ => max (-(f τ)) 0 := hfmeas.neg.max measurable_const
  have hnnp : ∀ τ : ℝ, 0 ≤ max (f τ) 0 := fun τ => le_max_right _ _
  have hnnm : ∀ τ : ℝ, 0 ≤ max (-(f τ)) 0 := fun τ => le_max_right _ _
  have habsp : ∀ τ : ℝ, |max (f τ) 0| * weight (α₁ + α₂) τ ≤ |f τ| * weight (α₁ + α₂) τ := by
    intro τ
    refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ τ)
    rcases le_total 0 (f τ) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
    · rw [max_eq_right h]
      simp
  have habsm : ∀ τ : ℝ, |max (-(f τ)) 0| * weight (α₁ + α₂) τ ≤ |f τ| * weight (α₁ + α₂) τ := by
    intro τ
    refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ τ)
    rcases le_total 0 (-(f τ)) with h | h
    · rw [max_eq_left h, abs_of_nonneg h, ← abs_neg]
      exact le_abs_self _
    · rw [max_eq_right h]
      simp
  have hintp : Integrable (fun τ : ℝ => |max (f τ) 0| * weight (α₁ + α₂) τ) := by
    refine hfint.mono' ?_ (Eventually.of_forall fun τ => ?_)
    · exact (((hmeasp.abs)).mul (continuous_weight _).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (weight_nonneg _ τ)]
      exact habsp τ
  have hintm : Integrable (fun τ : ℝ => |max (-(f τ)) 0| * weight (α₁ + α₂) τ) := by
    refine hfint.mono' ?_ (Eventually.of_forall fun τ => ?_)
    · exact (((hmeasm.abs)).mul (continuous_weight _).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (weight_nonneg _ τ)]
      exact habsm τ
  have hMp : MemM (α₁ + α₂) (densityMeasure fun τ : ℝ => max (f τ) 0) :=
    memM_densityMeasure hmeasp hnnp hintp
  have hMm : MemM (α₁ + α₂) (densityMeasure fun τ : ℝ => max (-(f τ)) 0) :=
    memM_densityMeasure hmeasm hnnm hintm
  obtain ⟨ν, hν, hprod⟩ := hU μ₁ μ₂ hm₁ hm₂
  have hσ₁ : MemM (α₁ + α₂) (ν + densityMeasure fun τ : ℝ => max (-(f τ)) 0) := by
    rw [MemM, integrable_add_measure]
    exact ⟨hν, hMm⟩
  -- the two transforms agree off the real axis
  have heq : ∀ z : ℂ, z.im ≠ 0 →
      cauchyStieltjes (α₁ + α₂) (ν + densityMeasure fun τ : ℝ => max (-(f τ)) 0) z
        = cauchyStieltjes (α₁ + α₂) (densityMeasure fun τ : ℝ => max (f τ) 0) z := by
    intro z hz
    have hip : Integrable (fun τ : ℝ =>
        max (f τ) 0 • (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) :=
      (integrable_densityMeasure_iff hmeasp hnnp).mp (integrable_cpow_sub hN0.le hMp hz)
    have him : Integrable (fun τ : ℝ =>
        max (-(f τ)) 0 • (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)) :=
      (integrable_densityMeasure_iff hmeasm hnnm).mp (integrable_cpow_sub hN0.le hMm hz)
    have hsub : (∫ τ : ℝ, max (f τ) 0 • (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ))
        - ∫ τ : ℝ, max (-(f τ)) 0 • (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
        = ∫ τ : ℝ, (f τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ) := by
      rw [← integral_sub hip him]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      show max (f τ) 0 • (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
          - max (-(f τ)) 0 • (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
        = (f τ : ℂ) * (z - (τ : ℂ)) ^ ((-(α₁ + α₂) : ℝ) : ℂ)
      rw [Complex.real_smul, Complex.real_smul, ← sub_mul, ← Complex.ofReal_sub,
        max_sub_max_neg]
    rw [cauchyStieltjes_add_measure hN0.le hν hMm hz, ← hprod z hz, hrep z hz,
      cauchyStieltjes, cauchyStieltjes,
      integral_densityMeasure hmeasm hnnm, integral_densityMeasure hmeasp hnnp]
    linear_combination -hsub
  obtain ⟨P, hPdeg, hPtest⟩ := exists_polynomial_of_cauchyStieltjes_eq hN0 hσ₁ hMp heq
  -- the degree bound
  have hdeg : ∀ k : ℕ, P.coeff k ≠ 0 → (k : ℝ) + 1 < a + b := by
    intro k hk
    have hkN : (k : ℝ) + 1 < α₁ + α₂ := by
      by_contra hcon
      exact hk (hPdeg k (not_lt.mp hcon))
    have h2 : (k : ℝ) < ((⌈α₁ + α₂ - 1⌉ : ℤ) : ℝ) :=
      lt_of_lt_of_le (by linarith) (Int.le_ceil _)
    have h3 : (k : ℤ) < ⌈α₁ + α₂ - 1⌉ := by exact_mod_cast h2
    have h5 : ((k : ℝ)) + 1 ≤ ((⌈α₁ + α₂ - 1⌉ : ℤ) : ℝ) := by exact_mod_cast h3
    linarith
  -- weak nonnegativity of `f + P` on the positive half line
  have hweak : ∀ φ : ℝ → ℝ, IsTest φ → (∀ τ : ℝ, 0 ≤ φ τ) → (∀ τ : ℝ, φ τ ≠ 0 → 0 < τ) →
      Integrable (fun τ : ℝ => (f τ + Polynomial.eval τ P) * φ τ) ∧
        0 ≤ ∫ τ : ℝ, (f τ + Polynomial.eval τ P) * φ τ := by
    intro φ hφ hφ0 _
    have hlfν : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_of_memM hN0.le hν
    have hlfp : IsLocallyFiniteMeasure (densityMeasure fun τ : ℝ => max (f τ) 0) :=
      isLocallyFiniteMeasure_of_memM hN0.le hMp
    have hlfm : IsLocallyFiniteMeasure (densityMeasure fun τ : ℝ => max (-(f τ)) 0) :=
      isLocallyFiniteMeasure_of_memM hN0.le hMm
    have hiν : Integrable φ ν := hφ.integrable ν
    have hip : Integrable φ (densityMeasure fun τ : ℝ => max (f τ) 0) := hφ.integrable _
    have him : Integrable φ (densityMeasure fun τ : ℝ => max (-(f τ)) 0) := hφ.integrable _
    have hipd : Integrable (fun τ : ℝ => max (f τ) 0 * φ τ) := by
      have h := (integrable_densityMeasure_iff hmeasp hnnp).mp hip
      simpa only [smul_eq_mul] using h
    have himd : Integrable (fun τ : ℝ => max (-(f τ)) 0 * φ τ) := by
      have h := (integrable_densityMeasure_iff hmeasm hnnm).mp him
      simpa only [smul_eq_mul] using h
    have hfd : Integrable (fun τ : ℝ => f τ * φ τ) := by
      refine (hipd.sub himd).congr (Eventually.of_forall fun τ => ?_)
      show max (f τ) 0 * φ τ - max (-(f τ)) 0 * φ τ = f τ * φ τ
      rw [← sub_mul, max_sub_max_neg]
    have hPd : Integrable (fun τ : ℝ => Polynomial.eval τ P * φ τ) :=
      ((P.continuous).mul hφ.continuous).integrable_of_hasCompactSupport
        (hφ.hasCompactSupport.mul_left)
    have hsum : Integrable (fun τ : ℝ => (f τ + Polynomial.eval τ P) * φ τ) := by
      refine (hfd.add hPd).congr (Eventually.of_forall fun τ => ?_)
      show f τ * φ τ + Polynomial.eval τ P * φ τ = (f τ + Polynomial.eval τ P) * φ τ
      ring
    refine ⟨hsum, ?_⟩
    have hsplit : (∫ τ : ℝ, max (f τ) 0 * φ τ) - ∫ τ : ℝ, max (-(f τ)) 0 * φ τ
        = ∫ τ : ℝ, f τ * φ τ := by
      rw [← integral_sub hipd himd]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      show max (f τ) 0 * φ τ - max (-(f τ)) 0 * φ τ = f τ * φ τ
      rw [← sub_mul, max_sub_max_neg]
    have hadd : (∫ τ : ℝ, (f τ + Polynomial.eval τ P) * φ τ)
        = (∫ τ : ℝ, f τ * φ τ) + ∫ τ : ℝ, Polynomial.eval τ P * φ τ := by
      rw [← integral_add hfd hPd]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      show (f τ + Polynomial.eval τ P) * φ τ = f τ * φ τ + Polynomial.eval τ P * φ τ
      ring
    have hkey := hPtest φ hφ
    rw [integral_add_measure hiν him,
      integral_densityMeasure hmeasm hnnm φ, integral_densityMeasure hmeasp hnnp φ] at hkey
    simp only [smul_eq_mul] at hkey
    have hν0 : 0 ≤ ∫ τ : ℝ, φ τ ∂ν := integral_nonneg fun τ => hφ0 τ
    rw [hadd]
    linarith
  have hptwise := nonneg_of_weak_nonneg
    (g := fun τ : ℝ => f τ + Polynomial.eval τ P)
    (hfcont.add (P.continuous).continuousOn) hweak
  exact false_of_lacunary_homogeneous (κ := a + b) hl₀ hhom hneg P hdeg hptwise

/-! ## The corner triangles -/

/-- **Elimination of the corner triangles off the even lattice (from a corner witness).**  For
`m₁, m₂ ≥ 1` and `δ₁, δ₂ ≥ 0` with `0 < δ₁` and `δ₁ + δ₂ < 1`, this lemma turns a
`CornerWitness` datum for `(2m₁ - δ₁, 2m₂ - δ₂)` into failure of universality; the witness itself
is constructed unconditionally in `CornerWitnessConstruction.cornerWitness_of_corner`, and the
unconditional theorem for all `0 < δ₁ + δ₂ < 1` is `UniversalPairs.not_universal_corner_triangle`.
The hypothesis `0 < δ₁` in the witness construction is the condition under which the corner
coefficient `C(α₁ - 2, 2m₁ + 2m₂ - 2)` is strictly positive (`cornerCoefficient_pos`); at `δ₁ = 0`
it vanishes (`cornerCoefficient_eq_zero`), which is why the even lattice survives and why the
companion case `δ₁ = 0 < δ₂` is reached by the reflection `t ↦ -t`, i.e. by `Universal.swap`. -/
theorem not_universal_corner_triangle {m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ}
    (hw : CornerWitness (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂)) :
    ¬ Universal (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂) :=
  not_universal_of_cornerWitness hw

/-- The companion case `δ₁ = 0 < δ₂`, reached from the previous one by the reflection
`t ↦ -t`. -/
theorem not_universal_corner_triangle_swap {m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ}
    (hw : CornerWitness (2 * (m₂ : ℝ) - δ₂) (2 * (m₁ : ℝ) - δ₁)) :
    ¬ Universal (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂) :=
  fun hU => not_universal_of_cornerWitness hw hU.swap

end CauchyStieltjesUniversalPairs.CornerTriangleElimination
