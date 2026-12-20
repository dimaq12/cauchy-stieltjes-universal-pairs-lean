/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.SignClassification

/-!
# A Bernstein function whose fractional power conjugate is not a Bernstein function

C. Batty, A. Gomilko and Yu. Tomilov, *Resolvent representations for functions of sectorial
operators*, Adv. Math. **308** (2017), 896–940, record in Proposition 3.3(2) (citing A. Gomilko
and Yu. Tomilov, *On subordination of holomorphic semigroups*, Adv. Math. **283** (2015), 155–194,
Proposition A.2) that for a Bernstein function `f` and `α ∈ (0, 1/2]` the *power conjugate*
`x ↦ f (x ^ α) ^ (1 / α)` is again a Bernstein function, and ask on p. 910 (and again in
Example 3.10) whether Proposition 3.3(2) extends to `α ∈ (1/2, 1)`.

This file answers that open question in the negative, unconditionally.  With the Bernstein function
`f x = 1 - exp (-x)` and `α = 99/100 ∈ (1/2, 1)` the power conjugate

  `F x = (1 - exp (-x ^ (99/100))) ^ (100/99)`

is *not* a Bernstein function.

## Contents

* `IsBernsteinFunction` – the textbook definition (Schilling–Song–Vondraček, Def. 3.1) on the
  open half line: smooth, nonnegative, and with alternating signs for all derivatives from the
  first on.
* `isBernsteinFunction_oneSubExp` – `1 - exp (-x)` is a Bernstein function.
* `hankel_nonneg` – for every Bernstein function `F`, every `m > 0` and every real vector `q`
  the Hankel quadratic form `∑ qᵢ qⱼ (-1)^{i+j} F^{(i+j+1)}(m)` is nonnegative.  The proof is
  by iterated integration by parts against the weight `(s-m)^K`, a limit `R → ∞`, and the
  representation of the resulting weighted Hankel sum as the integral of a square; no measure
  representation theorem is used.

-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000000

namespace CauchyStieltjesUniversalPairs
namespace PowerConjugationObstruction

open Set Filter MeasureTheory
open scoped Topology Nat ContDiff

/-! ## 1. Bernstein functions -/

/-- A *Bernstein function*: smooth on `(0, ∞)`, nonnegative there, and with the alternating
sign condition on all derivatives from the first on.  This is the textbook definition
(Schilling–Song–Vondraček, *Bernstein functions*, 2nd ed., Definition 3.1), stated on the open
half line. -/
def IsBernsteinFunction (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧
  (∀ x, 0 < x → 0 ≤ f x) ∧
  (∀ n : ℕ, ∀ x, 0 < x → 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv (n + 1) f x)

/-- The `n`-th derivative of `x ↦ exp (-x)`. -/
lemma iteratedDeriv_negExp (n : ℕ) :
    iteratedDeriv n (fun y : ℝ => Real.exp (-y)) = fun x : ℝ => (-1 : ℝ) ^ n * Real.exp (-x) := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have h2 := h1.const_mul ((-1 : ℝ) ^ n)
      have h3 : HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ n * Real.exp (-y))
          ((-1 : ℝ) ^ (n + 1) * Real.exp (-x)) x := by
        convert h2 using 1; ring
      exact h3.deriv

/-- `x ↦ 1 - exp (-x)` is a Bernstein function. -/
theorem isBernsteinFunction_oneSubExp :
    IsBernsteinFunction (fun x : ℝ => 1 - Real.exp (-x)) := by
  have hderiv : deriv (fun x : ℝ => 1 - Real.exp (-x)) = fun y : ℝ => Real.exp (-y) := by
    funext y
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_neg y).exp
    have h2 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-y)) y := by
      simpa using h1.const_sub (1 : ℝ)
    exact h2.deriv
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  · intro x hx
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · intro n x _
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_negExp]
    have : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Real.exp (-x)) = Real.exp (-x) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [this]
    exact (Real.exp_pos _).le

/-! ## 2. The Hankel lemma -/

/-- The sign-corrected iterated derivative `(-1)^k g^{(k)}`. -/
noncomputable def sgnDeriv (g : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * iteratedDeriv k g x

@[simp] lemma sgnDeriv_zero_apply (g : ℝ → ℝ) (x : ℝ) : sgnDeriv g 0 x = g x := by
  simp [sgnDeriv]

section CompletelyMonotone

variable {g : ℝ → ℝ}

/-- The derivative of the sign-corrected `k`-th derivative is minus the sign-corrected
`(k+1)`-st derivative. -/
lemma hasDerivAt_sgnDeriv (hsm : ContDiffOn ℝ ∞ g (Ioi 0)) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sgnDeriv g k) (-(sgnDeriv g (k + 1) x)) x := by
  have hlt : (k : WithTop ℕ∞) < ∞ := by exact_mod_cast ENat.natCast_lt_top k
  have h1 : DifferentiableOn ℝ (iteratedDerivWithin k g (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) :=
    hsm.differentiableOn_iteratedDerivWithin hlt (uniqueDiffOn_Ioi 0)
  have h2 : DifferentiableOn ℝ (iteratedDeriv k g) (Ioi (0 : ℝ)) :=
    h1.congr fun y hy => (iteratedDerivWithin_of_isOpen isOpen_Ioi hy).symm
  have h3 : DifferentiableAt ℝ (iteratedDeriv k g) x :=
    h2.differentiableAt (isOpen_Ioi.mem_nhds hx)
  have h4 : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
    have h := h3.hasDerivAt
    rwa [show iteratedDeriv (k + 1) g x = deriv (iteratedDeriv k g) x from
      congrFun iteratedDeriv_succ x]
  have h6 : -(sgnDeriv g (k + 1) x) = (-1 : ℝ) ^ k * iteratedDeriv (k + 1) g x := by
    simp only [sgnDeriv, pow_succ]
    ring
  rw [h6]
  exact h4.const_mul ((-1 : ℝ) ^ k)

lemma continuousOn_sgnDeriv (hsm : ContDiffOn ℝ ∞ g (Ioi 0)) (k : ℕ) :
    ContinuousOn (sgnDeriv g k) (Ioi 0) := fun _ hx =>
  ((hasDerivAt_sgnDeriv hsm k hx).continuousAt).continuousWithinAt

lemma intervalIntegrable_sgnDeriv (hsm : ContDiffOn ℝ ∞ g (Ioi 0)) (k K : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s => (s - a) ^ K * sgnDeriv g k s) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le ha hy.1
  exact ((continuous_id.sub continuous_const).pow K).continuousOn.mul
    ((continuousOn_sgnDeriv hsm k).mono hsub)

/-- The iterated-integration-by-parts quantity
`I(a,n,K,b) = (1/K!) ∫_a^b (s-a)^K (-1)^{n+K+1} g^{(n+K+1)}(s) ds`. -/
noncomputable def Ifun (g : ℝ → ℝ) (a : ℝ) (n K : ℕ) (b : ℝ) : ℝ :=
  (∫ s in a..b, (s - a) ^ K * sgnDeriv g (n + K + 1) s) / (K ! : ℝ)

/-- `I` is nonnegative: the integrand is a product of nonnegative factors. -/
lemma Ifun_nonneg (hsg : ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ sgnDeriv g k x) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (n K : ℕ) : 0 ≤ Ifun g a n K b := by
  apply div_nonneg _ (by positivity)
  apply intervalIntegral.integral_nonneg hab
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
  exact mul_nonneg (pow_nonneg (by linarith [hs.1]) K) (hsg _ _ hs0)

/-- Integration by parts: the step of the recursion in `K`. -/
lemma Ifun_succ (hsm : ContDiffOn ℝ ∞ g (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (n K : ℕ) :
    Ifun g a n (K + 1) b
      = Ifun g a n K b - (b - a) ^ (K + 1) / ((K + 1)! : ℝ) * sgnDeriv g (n + K + 1) b := by
  have hIcc : Set.uIcc a b = Icc a b := Set.uIcc_of_le hab
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le ha hy.1
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => (s - a) ^ (K + 1))
      (((K : ℝ) + 1) * (x - a) ^ K) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => s - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun s : ℝ => (s - a) ^ (K + 1))
        (((K + 1 : ℕ) : ℝ) * (x - a) ^ (K + 1 - 1) * 1) x := h1.pow (K + 1)
    simpa using h2
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt (sgnDeriv g (n + K + 1))
      (-(sgnDeriv g (n + K + 2) x)) x := by
    intro x hx
    rw [hIcc] at hx
    exact hasDerivAt_sgnDeriv hsm (n + K + 1) (hsub hx)
  have hu' : IntervalIntegrable (fun x : ℝ => ((K : ℝ) + 1) * (x - a) ^ K) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuous_const.mul ((continuous_id.sub continuous_const).pow K)).continuousOn
  have hv' : IntervalIntegrable (fun x => -(sgnDeriv g (n + K + 2) x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [hIcc]
    exact ((continuousOn_sgnDeriv hsm (n + K + 2)).mono hsub).neg
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [sub_self, zero_pow (Nat.succ_ne_zero K)] at hIBP
  have e1 : (∫ s in a..b, (s - a) ^ (K + 1) * -(sgnDeriv g (n + K + 2) s))
      = -(∫ s in a..b, (s - a) ^ (K + 1) * sgnDeriv g (n + K + 2) s) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext s
    ring
  have e2 : (∫ s in a..b, ((K : ℝ) + 1) * (s - a) ^ K * sgnDeriv g (n + K + 1) s)
      = ((K : ℝ) + 1) * ∫ s in a..b, (s - a) ^ K * sgnDeriv g (n + K + 1) s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  rw [e1, e2] at hIBP
  have hK : ((K + 1)! : ℝ) = ((K : ℝ) + 1) * (K ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hKpos : (0 : ℝ) < (K ! : ℝ) := by positivity
  have hK1pos : (0 : ℝ) < ((K : ℝ) + 1) := by positivity
  simp only [Ifun, show n + (K + 1) + 1 = n + K + 2 from rfl, hK]
  field_simp
  linarith [hIBP]

/-- The closed form of `I` after `K+1` integrations by parts. -/
lemma Ifun_closed (hsm : ContDiffOn ℝ ∞ g (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (n K : ℕ) :
    Ifun g a n K b
      = sgnDeriv g n a
        - ∑ k ∈ Finset.range (K + 1), (b - a) ^ k / (k ! : ℝ) * sgnDeriv g (n + k) b := by
  induction K with
  | zero =>
      have hFTC : (∫ s in a..b, -(sgnDeriv g (n + 1) s)) = sgnDeriv g n b - sgnDeriv g n a := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x hx
          rw [Set.uIcc_of_le hab] at hx
          exact hasDerivAt_sgnDeriv hsm n (lt_of_lt_of_le ha hx.1)
        · apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hab]
          have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le ha hy.1
          exact ((continuousOn_sgnDeriv hsm (n + 1)).mono hsub).neg
      rw [intervalIntegral.integral_neg] at hFTC
      simp only [Ifun, Nat.add_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
        div_one, zero_add, Finset.sum_range_one]
      linarith [hFTC]
  | succ K ih =>
      have hidx : n + (K + 1) = n + K + 1 := by omega
      rw [Ifun_succ hsm ha hab n K, ih]
      conv_rhs => rw [Finset.sum_range_succ, hidx]
      ring

/-- Every single term of the integration-by-parts expansion is dominated by `g^{(n)}`. -/
lemma single_term_le (hsm : ContDiffOn ℝ ∞ g (Ioi 0))
    (hsg : ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ sgnDeriv g k x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (n k : ℕ) : (b - a) ^ k / (k ! : ℝ) * sgnDeriv g (n + k) b ≤ sgnDeriv g n a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsum : ∑ l ∈ Finset.range (k + 1), (b - a) ^ l / (l ! : ℝ) * sgnDeriv g (n + l) b
      ≤ sgnDeriv g n a := by
    have h := Ifun_closed hsm ha hab n k
    have h0 := Ifun_nonneg hsg ha hab n k
    linarith [h, h0]
  have hterm : ∀ l ∈ Finset.range (k + 1),
      0 ≤ (b - a) ^ l / (l ! : ℝ) * sgnDeriv g (n + l) b := by
    intro l _
    exact mul_nonneg (div_nonneg (pow_nonneg (by linarith) l) (by positivity)) (hsg _ _ hb)
  calc (b - a) ^ k / (k ! : ℝ) * sgnDeriv g (n + k) b
      ≤ ∑ l ∈ Finset.range (k + 1), (b - a) ^ l / (l ! : ℝ) * sgnDeriv g (n + l) b :=
        Finset.single_le_sum hterm (by simp)
    _ ≤ sgnDeriv g n a := hsum

/-- Each sign-corrected derivative is antitone on `(0, ∞)`. -/
lemma sgnDeriv_antitone (hsm : ContDiffOn ℝ ∞ g (Ioi 0))
    (hsg : ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ sgnDeriv g k x) (n : ℕ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : sgnDeriv g n b ≤ sgnDeriv g n a := by
  have h := single_term_le hsm hsg ha hab n 0
  simpa using h

/-! ### Limits as the right endpoint tends to infinity -/

variable (hsm : ContDiffOn ℝ ∞ g (Ioi 0))
  (hsg : ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ sgnDeriv g k x)

include hsm hsg in
/-- If `g` tends to `0` at infinity then so does every sign-corrected derivative. -/
lemma tendsto_sgnDeriv_atTop (h0 : Tendsto g atTop (𝓝 0)) (n : ℕ) :
    Tendsto (sgnDeriv g n) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun a ha => by linarith⟩
  have hlim : Tendsto (fun x : ℝ => (n ! : ℝ) * g (x / 2)) atTop (𝓝 0) := by
    have h := (h0.comp hhalf).const_mul ((n ! : ℝ))
    simpa using h
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using hsg n x hx
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx2 : (0 : ℝ) < x / 2 := by linarith
    have hle : x / 2 ≤ x := by linarith
    have h := single_term_le hsm hsg hx2 hle 0 n
    rw [sgnDeriv_zero_apply, show x - x / 2 = x / 2 from by ring, zero_add] at h
    have h1 : (1 : ℝ) ≤ (x / 2) ^ n := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ sgnDeriv g n x := hsg _ _ (by linarith)
    have hfac : (0 : ℝ) < (n ! : ℝ) := by positivity
    have hA : 1 / (n ! : ℝ) * sgnDeriv g n x ≤ (x / 2) ^ n / (n ! : ℝ) * sgnDeriv g n x := by
      apply mul_le_mul_of_nonneg_right _ h2
      gcongr
    calc sgnDeriv g n x = (n ! : ℝ) * (1 / (n ! : ℝ) * sgnDeriv g n x) := by field_simp
      _ ≤ (n ! : ℝ) * ((x / 2) ^ n / (n ! : ℝ) * sgnDeriv g n x) :=
          mul_le_mul_of_nonneg_left hA hfac.le
      _ ≤ (n ! : ℝ) * g (x / 2) := mul_le_mul_of_nonneg_left h hfac.le

include hsm hsg in
/-- `(R - m)^k g^{(n+k)}(R) → 0`: use the expansion based at the midpoint `(m+R)/2`. -/
lemma tendsto_pow_mul_sgnDeriv (h0 : Tendsto g atTop (𝓝 0)) {m : ℝ} (hm : 0 < m) (n k : ℕ) :
    Tendsto (fun R : ℝ => (R - m) ^ k * sgnDeriv g (n + k) R) atTop (𝓝 0) := by
  have hmid : Tendsto (fun R : ℝ => (m + R) / 2) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b - m, fun a ha => by linarith⟩
  have hlim : Tendsto (fun R : ℝ => (2 : ℝ) ^ k * (k ! : ℝ) * sgnDeriv g n ((m + R) / 2)) atTop
      (𝓝 0) := by
    have h := ((tendsto_sgnDeriv_atTop hsm hsg h0 n).comp hmid).const_mul
      ((2 : ℝ) ^ k * (k ! : ℝ))
    simpa using h
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop m] with R hR
    exact mul_nonneg (pow_nonneg (by linarith) k) (hsg _ _ (by linarith))
  · filter_upwards [eventually_ge_atTop m] with R hR
    have ha : 0 < (m + R) / 2 := by linarith
    have hab : (m + R) / 2 ≤ R := by linarith
    have h := single_term_le hsm hsg ha hab n k
    rw [show R - (m + R) / 2 = (R - m) / 2 from by ring, div_pow] at h
    have hfac : (0 : ℝ) < (k ! : ℝ) := by positivity
    calc (R - m) ^ k * sgnDeriv g (n + k) R
        = ((2 : ℝ) ^ k * (k ! : ℝ))
            * ((R - m) ^ k / (2 : ℝ) ^ k / (k ! : ℝ) * sgnDeriv g (n + k) R) := by
          field_simp
      _ ≤ ((2 : ℝ) ^ k * (k ! : ℝ)) * sgnDeriv g n ((m + R) / 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (2 : ℝ) ^ k * (k ! : ℝ) * sgnDeriv g n ((m + R) / 2) := by ring

include hsm hsg in
/-- The integration-by-parts quantity converges to `(-1)^n g^{(n)}(m)`. -/
lemma tendsto_Ifun (h0 : Tendsto g atTop (𝓝 0)) {m : ℝ} (hm : 0 < m) (n K : ℕ) :
    Tendsto (fun R : ℝ => Ifun g m n K R) atTop (𝓝 (sgnDeriv g n m)) := by
  have hsum : Tendsto
      (fun R : ℝ => ∑ k ∈ Finset.range (K + 1), (R - m) ^ k / (k ! : ℝ) * sgnDeriv g (n + k) R)
      atTop (𝓝 0) := by
    have hterm : ∀ k ∈ Finset.range (K + 1),
        Tendsto (fun R : ℝ => (R - m) ^ k / (k ! : ℝ) * sgnDeriv g (n + k) R) atTop (𝓝 0) := by
      intro k _
      have h := (tendsto_pow_mul_sgnDeriv hsm hsg h0 hm n k).mul_const ((k ! : ℝ)⁻¹)
      rw [zero_mul] at h
      exact Filter.Tendsto.congr (fun R => by ring) h
    have h := tendsto_finsetSum (Finset.range (K + 1)) hterm
    simpa using h
  have heq : (fun R : ℝ => Ifun g m n K R) =ᶠ[atTop]
      (fun R : ℝ => sgnDeriv g n m
        - ∑ k ∈ Finset.range (K + 1), (R - m) ^ k / (k ! : ℝ) * sgnDeriv g (n + k) R) := by
    filter_upwards [eventually_ge_atTop m] with R hR using Ifun_closed hsm hm hR n K
  refine Filter.Tendsto.congr' heq.symm ?_
  have h := (tendsto_const_nhds (x := sgnDeriv g n m) (f := (atTop : Filter ℝ))).sub hsum
  simpa using h

/-! ### The weighted Hankel sum as an integral of a square -/

/-- A finite sum may be taken out of an interval integral. -/
lemma integral_finsetSum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
      have hi' : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
        fun j hj => hf j (Finset.mem_cons_of_mem hj)
      have hsum : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
        have h := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) s hi'
        have e : (∑ j ∈ s, f j) = fun x => ∑ j ∈ s, f j x := by
          funext x
          exact Finset.sum_apply x s f
        rwa [e] at h
      have hfi := hf i (Finset.mem_cons_self i s)
      calc (∫ x in a..b, ∑ j ∈ Finset.cons i s hi, f j x)
          = ∫ x in a..b, (f i x + ∑ j ∈ s, f j x) :=
            intervalIntegral.integral_congr fun x _ => Finset.sum_cons hi
        _ = (∫ x in a..b, f i x) + ∫ x in a..b, ∑ j ∈ s, f j x :=
            intervalIntegral.integral_add hfi hsum
        _ = (∫ x in a..b, f i x) + ∑ j ∈ s, ∫ x in a..b, f j x := by rw [ih hi']
        _ = ∑ j ∈ Finset.cons i s hi, ∫ x in a..b, f j x := (Finset.sum_cons hi).symm

include hsm hsg in
/-- The key positivity step: the weighted Hankel sum of the integration-by-parts quantities is
the integral of a square against a nonnegative weight, hence nonnegative. -/
lemma quad_Ifun_nonneg {m : ℝ} (hm : 0 < m) (D A : ℕ) (hA : 2 * D ≤ A) (q : ℕ → ℝ) {R : ℝ}
    (hR : m ≤ R) :
    0 ≤ ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
        q i * q j * ((A : ℝ) + 1) ^ (i + j) * ((A - (i + j))! : ℝ)
          * Ifun g m (i + j) (A - (i + j)) R := by
  set N : ℝ := (A : ℝ) + 1 with hN
  have hsub : Icc m R ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le hm hy.1
  have key : ∀ s : ℝ,
      (∑ i ∈ Finset.range (D + 1), q i * N ^ i * (s - m) ^ (D - i)) ^ 2
          * ((s - m) ^ (A - 2 * D) * sgnDeriv g (A + 1) s)
        = ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
            q i * q j * N ^ (i + j) * ((s - m) ^ (A - (i + j)) * sgnDeriv g (A + 1) s) := by
    intro s
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (D - i) + (D - j) + (A - 2 * D) = A - (i + j) := by omega
    have e1 : (s - m) ^ (A - (i + j))
        = (s - m) ^ (D - i) * (s - m) ^ (D - j) * (s - m) ^ (A - 2 * D) := by
      rw [← pow_add, ← pow_add, hpow]
    have e2 : N ^ (i + j) = N ^ i * N ^ j := pow_add N i j
    rw [e1, e2]
    ring
  have hII : ∀ i j : ℕ,
      IntervalIntegrable
        (fun s => q i * q j * N ^ (i + j) * ((s - m) ^ (A - (i + j)) * sgnDeriv g (A + 1) s))
        volume m R := by
    intro i j
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hR]
    exact continuousOn_const.mul
      ((((continuous_id.sub continuous_const).pow (A - (i + j))).continuousOn).mul
        ((continuousOn_sgnDeriv hsm (A + 1)).mono hsub))
  have hIIrow : ∀ i ∈ Finset.range (D + 1),
      IntervalIntegrable (fun s => ∑ j ∈ Finset.range (D + 1),
        q i * q j * N ^ (i + j) * ((s - m) ^ (A - (i + j)) * sgnDeriv g (A + 1) s))
        volume m R := by
    intro i _
    have h := IntervalIntegrable.sum (μ := volume) (a := m) (b := R) (Finset.range (D + 1))
      (fun j _ => hII i j)
    have e : (∑ j ∈ Finset.range (D + 1), fun s =>
        q i * q j * N ^ (i + j) * ((s - m) ^ (A - (i + j)) * sgnDeriv g (A + 1) s))
        = fun s => ∑ j ∈ Finset.range (D + 1),
          q i * q j * N ^ (i + j) * ((s - m) ^ (A - (i + j)) * sgnDeriv g (A + 1) s) := by
      funext s
      exact Finset.sum_apply s _ _
    rwa [e] at h
  have hint : (∫ s in m..R, (∑ i ∈ Finset.range (D + 1), q i * N ^ i * (s - m) ^ (D - i)) ^ 2
        * ((s - m) ^ (A - 2 * D) * sgnDeriv g (A + 1) s))
      = ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
          q i * q j * N ^ (i + j) * ((A - (i + j))! : ℝ)
            * Ifun g m (i + j) (A - (i + j)) R := by
    have h1 : (∫ s in m..R, (∑ i ∈ Finset.range (D + 1), q i * N ^ i * (s - m) ^ (D - i)) ^ 2
          * ((s - m) ^ (A - 2 * D) * sgnDeriv g (A + 1) s))
        = ∫ s in m..R, ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
            q i * q j * N ^ (i + j) * ((s - m) ^ (A - (i + j)) * sgnDeriv g (A + 1) s) :=
      intervalIntegral.integral_congr fun s _ => key s
    rw [h1, integral_finsetSum' _ _ _ _ hIIrow]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum' _ _ _ _ (fun j _ => hII i j)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hidx : (i + j) + (A - (i + j)) + 1 = A + 1 := by omega
    have hfac : (0 : ℝ) < ((A - (i + j))! : ℝ) := by positivity
    rw [intervalIntegral.integral_const_mul]
    simp only [Ifun, hidx]
    field_simp
  rw [← hint]
  apply intervalIntegral.integral_nonneg hR
  intro s hs
  exact mul_nonneg (sq_nonneg _)
    (mul_nonneg (pow_nonneg (by linarith [hs.1]) _) (hsg _ _ (hsub hs)))

include hsm hsg in
/-- Letting `R → ∞` in `quad_Ifun_nonneg`. -/
lemma weighted_hankel_nonneg (h0 : Tendsto g atTop (𝓝 0)) {m : ℝ} (hm : 0 < m) (D A : ℕ)
    (hA : 2 * D ≤ A) (q : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
        q i * q j * ((A : ℝ) + 1) ^ (i + j) * ((A - (i + j))! : ℝ) * sgnDeriv g (i + j) m := by
  have hlim : Tendsto (fun R : ℝ => ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
      q i * q j * ((A : ℝ) + 1) ^ (i + j) * ((A - (i + j))! : ℝ)
        * Ifun g m (i + j) (A - (i + j)) R) atTop
      (𝓝 (∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
        q i * q j * ((A : ℝ) + 1) ^ (i + j) * ((A - (i + j))! : ℝ) * sgnDeriv g (i + j) m)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (tendsto_Ifun hsm hsg h0 hm (i + j) (A - (i + j))).const_mul _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop m] with R hR
  exact quad_Ifun_nonneg hsm hsg hm D A hA q hR

/-! ### Removing the weights -/

/-- The weight `(A+1)^n (A-n)! / A!`; it tends to `1` as `A → ∞`. -/
noncomputable def wgt (A n : ℕ) : ℝ := ((A : ℝ) + 1) ^ n * ((A - n)! : ℝ) / (A ! : ℝ)

lemma wgt_zero (A : ℕ) : wgt A 0 = 1 := by
  simp only [wgt, pow_zero, one_mul, Nat.sub_zero]
  exact div_self (by positivity)

lemma wgt_succ {A n : ℕ} (hn : n < A) :
    wgt A (n + 1) = wgt A n * (((A : ℝ) + 1) / ((A : ℝ) - (n : ℝ))) := by
  have hcast : ((A - (n + 1) : ℕ) : ℝ) = (A : ℝ) - (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h1 : A - n = (A - (n + 1)) + 1 := by omega
  have h2 : ((A - n)! : ℝ) = ((A : ℝ) - (n : ℝ)) * ((A - (n + 1))! : ℝ) := by
    rw [h1, Nat.factorial_succ]
    push_cast
    rw [hcast]
    ring
  have hAn : ((A : ℝ) - (n : ℝ)) ≠ 0 := by
    have hlt : (n : ℝ) < (A : ℝ) := by exact_mod_cast hn
    linarith
  have hfac : ((A)! : ℝ) ≠ 0 := by positivity
  simp only [wgt, h2, pow_succ]
  field_simp

/-- `(M + c₁)/(M + c₂) → 1` as the natural number `M` tends to infinity. -/
lemma tendsto_ratio_one (c₁ c₂ : ℝ) :
    Tendsto (fun M : ℕ => ((M : ℝ) + c₁) / ((M : ℝ) + c₂)) atTop (𝓝 1) := by
  have hden : Tendsto (fun M : ℕ => (M : ℝ) + c₂) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (b - c₂)
    refine ⟨k, fun a ha => ?_⟩
    have hka : (k : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have h0 : Tendsto (fun M : ℕ => (c₁ - c₂) / ((M : ℝ) + c₂)) atTop (𝓝 0) :=
    hden.const_div_atTop (c₁ - c₂)
  have heq : (fun M : ℕ => ((M : ℝ) + c₁) / ((M : ℝ) + c₂)) =ᶠ[atTop]
      (fun M : ℕ => 1 + (c₁ - c₂) / ((M : ℝ) + c₂)) := by
    filter_upwards [hden.eventually_gt_atTop 0] with M hM
    field_simp
    ring
  refine Filter.Tendsto.congr' heq.symm ?_
  simpa using tendsto_const_nhds.add h0

lemma tendsto_wgt_one (D : ℕ) : ∀ n ≤ 2 * D + 1,
    Tendsto (fun M : ℕ => wgt (2 * D + 1 + M) n) atTop (𝓝 1) := by
  intro n
  induction n with
  | zero => intro _; simp [wgt_zero]
  | succ n ih =>
      intro hn
      have hn' : n ≤ 2 * D + 1 := by omega
      have hstep : ∀ M : ℕ, wgt (2 * D + 1 + M) (n + 1)
          = wgt (2 * D + 1 + M) n
            * ((((2 * D + 1 + M : ℕ) : ℝ) + 1) / (((2 * D + 1 + M : ℕ) : ℝ) - (n : ℝ))) :=
        fun M => wgt_succ (by omega)
      have hratio : Tendsto
          (fun M : ℕ =>
            (((2 * D + 1 + M : ℕ) : ℝ) + 1) / (((2 * D + 1 + M : ℕ) : ℝ) - (n : ℝ)))
          atTop (𝓝 1) := by
        refine Filter.Tendsto.congr (fun M => ?_)
          (tendsto_ratio_one (2 * (D : ℝ) + 2) (2 * (D : ℝ) + 1 - (n : ℝ)))
        push_cast
        ring
      have h := (ih hn').mul hratio
      rw [mul_one] at h
      exact Filter.Tendsto.congr (fun M => (hstep M).symm) h

include hsm hsg in
/-- The Hankel quadratic form built from the sign-corrected derivatives of a completely
monotone function vanishing at infinity is nonnegative. -/
theorem hankel_sgnDeriv_nonneg (h0 : Tendsto g atTop (𝓝 0)) {m : ℝ} (hm : 0 < m) (D : ℕ)
    (q : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
        q i * q j * sgnDeriv g (i + j) m := by
  have hstep : ∀ M : ℕ, 0 ≤ ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
      q i * q j * wgt (2 * D + 1 + M) (i + j) * sgnDeriv g (i + j) m := by
    intro M
    have hA : 2 * D ≤ 2 * D + 1 + M := by omega
    have h := weighted_hankel_nonneg hsm hsg h0 hm D (2 * D + 1 + M) hA q
    have hfac : (0 : ℝ) < ((2 * D + 1 + M)! : ℝ) := by positivity
    have hdiv := div_nonneg h hfac.le
    refine le_of_le_of_eq hdiv ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [wgt]
    field_simp
  have hlim : Tendsto (fun M : ℕ => ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
      q i * q j * wgt (2 * D + 1 + M) (i + j) * sgnDeriv g (i + j) m) atTop
      (𝓝 (∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
        q i * q j * sgnDeriv g (i + j) m)) := by
    refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
    have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h := ((tendsto_wgt_one D (i + j) (by omega)).const_mul (q i * q j)).mul_const
      (sgnDeriv g (i + j) m)
    rw [mul_one] at h
    exact h
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hstep)

end CompletelyMonotone

/-- Iterated derivatives of order at least one are unchanged by subtracting a constant. -/
lemma iteratedDeriv_succ_sub_const (f : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun x => f x - c) = iteratedDeriv (k + 1) f := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  congr 1
  funext x
  exact deriv_sub_const c

/-- **The Hankel lemma.**  For every Bernstein function `F`, every `m > 0` and every real
vector `q`, the Hankel quadratic form built from the derivatives of `F` of order at least one
is nonnegative.  No measure representation theorem is used: the proof runs through iterated
integration by parts, a limit of the right endpoint, and the representation of the resulting
weighted Hankel sum as the integral of a square. -/
theorem hankel_nonneg {F : ℝ → ℝ} (hF : IsBernsteinFunction F) {m : ℝ} (hm : 0 < m) (D : ℕ)
    (q : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
        q i * q j * (-1 : ℝ) ^ (i + j) * iteratedDeriv (i + j + 1) F m := by
  obtain ⟨hFsm, _, hFsg⟩ := hF
  set g : ℝ → ℝ := deriv F with hg
  have hsm : ContDiffOn ℝ ∞ g (Ioi 0) := hFsm.deriv_of_isOpen isOpen_Ioi (by simp)
  have hsg : ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ sgnDeriv g k x := by
    intro k x hx
    have h := hFsg k x hx
    rw [iteratedDeriv_succ'] at h
    exact h
  have hganti : ∀ a b : ℝ, 0 < a → a ≤ b → g b ≤ g a := by
    intro a b ha hab
    have h := sgnDeriv_antitone hsm hsg 0 ha hab
    simpa using h
  have hgnn : ∀ x : ℝ, 0 < x → 0 ≤ g x := by
    intro x hx
    have h := hsg 0 x hx
    simpa using h
  set G : ℝ → ℝ := fun x => g (max 1 x) with hG
  have hGanti : Antitone G := by
    intro x y hxy
    exact hganti (max 1 x) (max 1 y) (lt_of_lt_of_le one_pos (le_max_left 1 x))
      (max_le_max le_rfl hxy)
  have hGbdd : BddBelow (Set.range G) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hgnn _ (lt_of_lt_of_le one_pos (le_max_left 1 x))
  have hGlim := tendsto_atTop_ciInf hGanti hGbdd
  set L : ℝ := ⨅ x, G x with hL
  have hglim : Tendsto g atTop (𝓝 L) := by
    refine Filter.Tendsto.congr' ?_ hGlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp [hG, max_eq_right hx]
  have hLnn : 0 ≤ L := by
    refine ge_of_tendsto hglim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using hgnn x hx
  have hLle : ∀ x : ℝ, 0 < x → L ≤ g x := by
    intro x hx
    refine le_of_tendsto hglim ?_
    filter_upwards [eventually_ge_atTop x] with y hy using hganti x y hx hy
  set g' : ℝ → ℝ := fun x => g x - L with hg'
  have hsm' : ContDiffOn ℝ ∞ g' (Ioi 0) := hsm.sub contDiffOn_const
  have hiter : ∀ k : ℕ, ∀ x : ℝ, sgnDeriv g' (k + 1) x = sgnDeriv g (k + 1) x := by
    intro k x
    simp only [sgnDeriv, hg', iteratedDeriv_succ_sub_const]
  have hsg' : ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ sgnDeriv g' k x := by
    intro k x hx
    cases k with
    | zero => simpa [hg'] using sub_nonneg.mpr (hLle x hx)
    | succ k =>
        rw [hiter k x]
        exact hsg _ _ hx
  have h0' : Tendsto g' atTop (𝓝 0) := by
    have h := hglim.sub (tendsto_const_nhds (x := L) (f := (atTop : Filter ℝ)))
    simpa using h
  have hmain := hankel_sgnDeriv_nonneg hsm' hsg' h0' hm D q
  have hcmp : ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
        q i * q j * sgnDeriv g' (i + j) m
      ≤ ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
        q i * q j * sgnDeriv g (i + j) m := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rcases Nat.eq_zero_or_pos (i + j) with h | h
    · obtain ⟨hi0, hj0⟩ : i = 0 ∧ j = 0 := by omega
      subst hi0
      subst hj0
      simp only [Nat.add_zero, sgnDeriv_zero_apply, hg']
      nlinarith [mul_self_nonneg (q 0), hLnn]
    · obtain ⟨k, hk⟩ : ∃ k, i + j = k + 1 := ⟨i + j - 1, by omega⟩
      rw [hk, hiter k m]
  have hfinal : 0 ≤ ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
      q i * q j * sgnDeriv g (i + j) m := le_trans hmain hcmp
  refine le_of_le_of_eq hfinal ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [sgnDeriv, hg, iteratedDeriv_succ']
  ring

/-! ## 3. Bivariate integer polynomials in Horner form

A bivariate polynomial `∑ c i j * u^i * E^j` with integer coefficients is stored as a list of
lists: entry `i` of the outer list is the list of `E`-coefficients of `u^i`.  All operations
below are plain structural recursions, so the kernel can evaluate them. -/

/-- Coefficients of a polynomial in `E`, in increasing order of the degree. -/
abbrev Pol : Type := List ℤ

/-- Coefficients of a bivariate polynomial in `u, E`. -/
abbrev Arr : Type := List Pol

def padd : Pol → Pol → Pol
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

def pscale (k : ℤ) : Pol → Pol
  | [] => []
  | a :: p => (k * a) :: pscale k p

def aadd : Arr → Arr → Arr
  | [], B => B
  | r :: A, [] => r :: A
  | r :: A, s :: B => padd r s :: aadd A B

def ascale (k : ℤ) : Arr → Arr
  | [] => []
  | r :: A => pscale k r :: ascale k A

/-- Multiplication by `u`. -/
def mulU (A : Arr) : Arr := [] :: A

/-- Multiplication by `E`. -/
def mulE : Arr → Arr
  | [] => []
  | r :: A => (0 :: r) :: mulE A

def pmulOneSubE (r : Pol) : Pol := padd r (pscale (-1) (0 :: r))

/-- Multiplication by `1 - E`. -/
def mulOneSubE : Arr → Arr
  | [] => []
  | r :: A => pmulOneSubE r :: mulOneSubE A

/-- Multiplication by `(1 - E)^k`. -/
def mulOneSubEp : ℕ → Arr → Arr
  | 0, A => A
  | k + 1, A => mulOneSubE (mulOneSubEp k A)

/-- Formal derivative with respect to `E`. -/
def pd : Pol → Pol
  | [] => []
  | _ :: p => padd p (0 :: pd p)

/-- Formal derivative with respect to `u`. -/
def tu : Arr → Arr
  | [] => []
  | _ :: A => aadd A (mulU (tu A))

/-- Formal derivative with respect to `E`, applied row by row. -/
def amapPd : Arr → Arr
  | [] => []
  | r :: A => pd r :: amapPd A

/-- The operator `u ∂_u - u E ∂_E`, which is `x (d/dx) / α` in the variables `u = x^α`,
`E = exp (-u)`. -/
def tt (A : Arr) : Arr := aadd (mulU (tu A)) (ascale (-1) (mulU (mulE (amapPd A))))

/-- Horner evaluation of a polynomial in `E`. -/
def pevalR : Pol → ℝ → ℝ
  | [], _ => 0
  | a :: p, E => (a : ℝ) + E * pevalR p E

/-- Horner evaluation of a bivariate polynomial. -/
def aevalR : Arr → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: A, u, E => pevalR r E + u * aevalR A u E

@[simp] lemma pevalR_nil (E : ℝ) : pevalR [] E = 0 := rfl

@[simp] lemma pevalR_cons (a : ℤ) (p : Pol) (E : ℝ) :
    pevalR (a :: p) E = (a : ℝ) + E * pevalR p E := rfl

@[simp] lemma aevalR_nil (u E : ℝ) : aevalR [] u E = 0 := rfl

@[simp] lemma aevalR_cons (r : Pol) (A : Arr) (u E : ℝ) :
    aevalR (r :: A) u E = pevalR r E + u * aevalR A u E := rfl

@[simp] lemma pevalR_padd (p q : Pol) (E : ℝ) :
    pevalR (padd p q) E = pevalR p E + pevalR q E := by
  induction p generalizing q with
  | nil => cases q <;> simp [padd]
  | cons a p ih =>
      cases q with
      | nil => simp [padd]
      | cons b q =>
          simp only [padd, pevalR_cons, ih]
          push_cast
          ring

@[simp] lemma pevalR_pscale (k : ℤ) (p : Pol) (E : ℝ) :
    pevalR (pscale k p) E = (k : ℝ) * pevalR p E := by
  induction p with
  | nil => simp [pscale]
  | cons a p ih =>
      simp only [pscale, pevalR_cons, ih]
      push_cast
      ring

@[simp] lemma aevalR_aadd (A B : Arr) (u E : ℝ) :
    aevalR (aadd A B) u E = aevalR A u E + aevalR B u E := by
  induction A generalizing B with
  | nil => cases B <;> simp [aadd]
  | cons r A ih =>
      cases B with
      | nil => simp [aadd]
      | cons s B =>
          simp only [aadd, aevalR_cons, ih, pevalR_padd]
          ring

@[simp] lemma aevalR_ascale (k : ℤ) (A : Arr) (u E : ℝ) :
    aevalR (ascale k A) u E = (k : ℝ) * aevalR A u E := by
  induction A with
  | nil => simp [ascale]
  | cons r A ih =>
      simp only [ascale, aevalR_cons, ih, pevalR_pscale]
      ring

@[simp] lemma aevalR_mulU (A : Arr) (u E : ℝ) : aevalR (mulU A) u E = u * aevalR A u E := by
  simp [mulU]

@[simp] lemma aevalR_mulE (A : Arr) (u E : ℝ) : aevalR (mulE A) u E = E * aevalR A u E := by
  induction A with
  | nil => simp [mulE]
  | cons r A ih =>
      simp only [mulE, aevalR_cons, ih, pevalR_cons, Int.cast_zero]
      ring

@[simp] lemma pevalR_pmulOneSubE (r : Pol) (E : ℝ) :
    pevalR (pmulOneSubE r) E = (1 - E) * pevalR r E := by
  simp only [pmulOneSubE, pevalR_padd, pevalR_pscale, pevalR_cons]
  push_cast
  ring

@[simp] lemma aevalR_mulOneSubE (A : Arr) (u E : ℝ) :
    aevalR (mulOneSubE A) u E = (1 - E) * aevalR A u E := by
  induction A with
  | nil => simp [mulOneSubE]
  | cons r A ih =>
      simp only [mulOneSubE, aevalR_cons, ih, pevalR_pmulOneSubE]
      ring

lemma aevalR_mulOneSubEp (k : ℕ) (A : Arr) (u E : ℝ) :
    aevalR (mulOneSubEp k A) u E = (1 - E) ^ k * aevalR A u E := by
  induction k with
  | zero => simp [mulOneSubEp]
  | succ k ih =>
      simp only [mulOneSubEp, aevalR_mulOneSubE, ih, pow_succ]
      ring

/-- Chain rule for the Horner evaluation of a polynomial in `E`. -/
lemma hasDerivAt_pevalR (p : Pol) {e : ℝ → ℝ} {e' x : ℝ} (he : HasDerivAt e e' x) :
    HasDerivAt (fun y => pevalR p (e y)) (e' * pevalR (pd p) (e x)) x := by
  induction p with
  | nil => simpa [pd] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
      have h1 : HasDerivAt (fun y => e y * pevalR p (e y))
          (e' * pevalR p (e x) + e x * (e' * pevalR (pd p) (e x))) x := he.mul ih
      have h2 := h1.const_add ((a : ℝ))
      have e4 : e' * pevalR (pd (a :: p)) (e x)
          = e' * pevalR p (e x) + e x * (e' * pevalR (pd p) (e x)) := by
        simp only [pd, pevalR_padd, pevalR_cons]
        push_cast
        ring
      rw [e4]
      exact h2

/-- Chain rule for the Horner evaluation of a bivariate polynomial. -/
lemma hasDerivAt_aevalR (A : Arr) {uf e : ℝ → ℝ} {u' e' x : ℝ}
    (hu : HasDerivAt uf u' x) (he : HasDerivAt e e' x) :
    HasDerivAt (fun y => aevalR A (uf y) (e y))
      (u' * aevalR (tu A) (uf x) (e x) + e' * aevalR (amapPd A) (uf x) (e x)) x := by
  induction A with
  | nil => simpa [tu, amapPd] using hasDerivAt_const x (0 : ℝ)
  | cons r A ih =>
      have h1 : HasDerivAt (fun y => pevalR r (e y)) (e' * pevalR (pd r) (e x)) x :=
        hasDerivAt_pevalR r he
      have h2 : HasDerivAt (fun y => uf y * aevalR A (uf y) (e y))
          (u' * aevalR A (uf x) (e x)
            + uf x * (u' * aevalR (tu A) (uf x) (e x)
              + e' * aevalR (amapPd A) (uf x) (e x))) x := hu.mul ih
      have h3 := h1.add h2
      have e4 : u' * aevalR (tu (r :: A)) (uf x) (e x)
            + e' * aevalR (amapPd (r :: A)) (uf x) (e x)
          = e' * pevalR (pd r) (e x) + (u' * aevalR A (uf x) (e x)
            + uf x * (u' * aevalR (tu A) (uf x) (e x)
              + e' * aevalR (amapPd A) (uf x) (e x))) := by
        simp only [tu, amapPd, aevalR_aadd, aevalR_mulU, aevalR_cons]
        ring
      rw [e4]
      exact h3

lemma aevalR_tt (A : Arr) (u E : ℝ) :
    aevalR (tt A) u E = u * aevalR (tu A) u E - u * E * aevalR (amapPd A) u E := by
  simp only [tt, aevalR_aadd, aevalR_ascale, aevalR_mulU, aevalR_mulE]
  push_cast
  ring

/-! ### Monotonicity for arrays with nonnegative coefficients -/

lemma pevalR_nonneg {p : Pol} (hp : ∀ a ∈ p, 0 ≤ a) {E : ℝ} (hE : 0 ≤ E) : 0 ≤ pevalR p E := by
  induction p with
  | nil => simp
  | cons a p ih =>
      have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp a (by simp)
      have h := ih fun b hb => hp b (by simp [hb])
      simp only [pevalR_cons]
      nlinarith

lemma pevalR_mono {p : Pol} (hp : ∀ a ∈ p, 0 ≤ a) {E F : ℝ} (hE : 0 ≤ E) (hEF : E ≤ F) :
    pevalR p E ≤ pevalR p F := by
  induction p with
  | nil => simp
  | cons a p ih =>
      have hp' : ∀ b ∈ p, 0 ≤ b := fun b hb => hp b (by simp [hb])
      have h := ih hp'
      have h0 : 0 ≤ pevalR p E := pevalR_nonneg hp' hE
      simp only [pevalR_cons]
      have : E * pevalR p E ≤ F * pevalR p F :=
        mul_le_mul hEF h h0 (le_trans hE hEF)
      linarith

lemma aevalR_nonneg {A : Arr} (hA : ∀ r ∈ A, ∀ a ∈ r, 0 ≤ a) {u E : ℝ} (hu : 0 ≤ u)
    (hE : 0 ≤ E) : 0 ≤ aevalR A u E := by
  induction A with
  | nil => simp
  | cons r A ih =>
      have h1 : 0 ≤ pevalR r E := pevalR_nonneg (hA r (by simp)) hE
      have h2 := ih fun s hs => hA s (by simp [hs])
      simp only [aevalR_cons]
      nlinarith

lemma aevalR_mono {A : Arr} (hA : ∀ r ∈ A, ∀ a ∈ r, 0 ≤ a) {u E v F : ℝ} (hu : 0 ≤ u)
    (hE : 0 ≤ E) (huv : u ≤ v) (hEF : E ≤ F) : aevalR A u E ≤ aevalR A v F := by
  induction A with
  | nil => simp
  | cons r A ih =>
      have hA' : ∀ s ∈ A, ∀ a ∈ s, 0 ≤ a := fun s hs => hA s (by simp [hs])
      have h1 : pevalR r E ≤ pevalR r F := pevalR_mono (hA r (by simp)) hE hEF
      have h2 := ih hA'
      have h3 : 0 ≤ aevalR A u E := aevalR_nonneg hA' hu hE
      simp only [aevalR_cons]
      have : u * aevalR A u E ≤ v * aevalR A v F := mul_le_mul huv h2 h3 (le_trans hu huv)
      linarith

/-! ### Splitting an array into its positive and negative parts -/

def ipos (a : ℤ) : ℤ := if 0 ≤ a then a else 0
def ineg (a : ℤ) : ℤ := if 0 ≤ a then 0 else -a

lemma ipos_nonneg (a : ℤ) : 0 ≤ ipos a := by unfold ipos; split <;> omega
lemma ineg_nonneg (a : ℤ) : 0 ≤ ineg a := by unfold ineg; split <;> omega
lemma ipos_sub_ineg (a : ℤ) : ipos a - ineg a = a := by unfold ipos ineg; split <;> omega

def ppos : Pol → Pol
  | [] => []
  | a :: p => ipos a :: ppos p

def pneg : Pol → Pol
  | [] => []
  | a :: p => ineg a :: pneg p

def apos : Arr → Arr
  | [] => []
  | r :: A => ppos r :: apos A

def aneg : Arr → Arr
  | [] => []
  | r :: A => pneg r :: aneg A

lemma ppos_nonneg (p : Pol) : ∀ a ∈ ppos p, 0 ≤ a := by
  induction p with
  | nil => simp [ppos]
  | cons a p ih =>
      intro b hb
      rcases List.mem_cons.mp (by simpa [ppos] using hb) with h | h
      · exact h ▸ ipos_nonneg a
      · exact ih b h

lemma pneg_nonneg (p : Pol) : ∀ a ∈ pneg p, 0 ≤ a := by
  induction p with
  | nil => simp [pneg]
  | cons a p ih =>
      intro b hb
      rcases List.mem_cons.mp (by simpa [pneg] using hb) with h | h
      · exact h ▸ ineg_nonneg a
      · exact ih b h

lemma apos_nonneg (A : Arr) : ∀ r ∈ apos A, ∀ a ∈ r, 0 ≤ a := by
  induction A with
  | nil => simp [apos]
  | cons r A ih =>
      intro s hs
      rcases List.mem_cons.mp (by simpa [apos] using hs) with h | h
      · exact h ▸ ppos_nonneg r
      · exact ih s h

lemma aneg_nonneg (A : Arr) : ∀ r ∈ aneg A, ∀ a ∈ r, 0 ≤ a := by
  induction A with
  | nil => simp [aneg]
  | cons r A ih =>
      intro s hs
      rcases List.mem_cons.mp (by simpa [aneg] using hs) with h | h
      · exact h ▸ pneg_nonneg r
      · exact ih s h

lemma pevalR_split (p : Pol) (E : ℝ) :
    pevalR p E = pevalR (ppos p) E - pevalR (pneg p) E := by
  induction p with
  | nil => simp [ppos, pneg]
  | cons a p ih =>
      have ha : ((ipos a : ℤ) : ℝ) - ((ineg a : ℤ) : ℝ) = (a : ℝ) := by
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (ipos_sub_ineg a)
      simp only [ppos, pneg, pevalR_cons, ih]
      linarith [ha, mul_sub E (pevalR (ppos p) E) (pevalR (pneg p) E)]

lemma aevalR_split (A : Arr) (u E : ℝ) :
    aevalR A u E = aevalR (apos A) u E - aevalR (aneg A) u E := by
  induction A with
  | nil => simp [apos, aneg]
  | cons r A ih =>
      simp only [apos, aneg, aevalR_cons, ih]
      rw [pevalR_split r E]
      ring

/-- Outward rounding: a bivariate polynomial evaluated inside a box is bounded by the value of
its positive part at the upper corner minus the value of its negative part at the lower
corner. -/
lemma aevalR_le_corner (A : Arr) {u E ul uh El Eh : ℝ} (hul : 0 ≤ ul) (hEl : 0 ≤ El)
    (h1 : ul ≤ u) (h2 : u ≤ uh) (h3 : El ≤ E) (h4 : E ≤ Eh) :
    aevalR A u E ≤ aevalR (apos A) uh Eh - aevalR (aneg A) ul El := by
  have hu0 : 0 ≤ u := le_trans hul h1
  have hE0 : 0 ≤ E := le_trans hEl h3
  have hp : aevalR (apos A) u E ≤ aevalR (apos A) uh Eh :=
    aevalR_mono (apos_nonneg A) hu0 hE0 h2 h4
  have hn : aevalR (aneg A) ul El ≤ aevalR (aneg A) u E :=
    aevalR_mono (aneg_nonneg A) hul hEl h1 h3
  rw [aevalR_split]
  linarith

/-! ### Homogeneous integer evaluation -/

/-- `pevS k p e d = ∑_j p_j e^j d^(k-j)`, an integer. -/
def pevS : ℕ → Pol → ℤ → ℤ → ℤ
  | _, [], _, _ => 0
  | 0, a :: _, _, _ => a
  | k + 1, a :: p, e, d => a * d ^ (k + 1) + e * pevS k p e d

/-- `aevS ku ke A v e d = d^(ku+ke) * (value of A at (v/d, e/d))`, an integer. -/
def aevS : ℕ → ℕ → Arr → ℤ → ℤ → ℤ → ℤ
  | _, _, [], _, _, _ => 0
  | 0, ke, r :: _, _, e, d => pevS ke r e d
  | ku + 1, ke, r :: A, v, e, d => pevS ke r e d * d ^ (ku + 1) + v * aevS ku ke A v e d

lemma pevS_eq : ∀ (p : Pol) (k : ℕ), p.length ≤ k + 1 → ∀ e d : ℤ, (d : ℝ) ≠ 0 →
    ((pevS k p e d : ℤ) : ℝ) = (d : ℝ) ^ k * pevalR p ((e : ℝ) / (d : ℝ))
  | [], k, _, e, d, _ => by simp [pevS]
  | a :: p, 0, hk, e, d, _ => by
      have hp : p = [] := by
        have : p.length = 0 := by simpa using hk
        simpa using this
      subst hp
      simp [pevS]
  | a :: p, k + 1, hk, e, d, hd => by
      have hp : p.length ≤ k + 1 := by simpa using hk
      have ih := pevS_eq p k hp e d hd
      simp only [pevS, pevalR_cons]
      push_cast
      rw [ih]
      field_simp
      ring

lemma aevS_eq : ∀ (A : Arr) (ku ke : ℕ), A.length ≤ ku + 1 → (∀ r ∈ A, r.length ≤ ke + 1) →
    ∀ v e d : ℤ, (d : ℝ) ≠ 0 →
    ((aevS ku ke A v e d : ℤ) : ℝ)
      = (d : ℝ) ^ (ku + ke) * aevalR A ((v : ℝ) / (d : ℝ)) ((e : ℝ) / (d : ℝ))
  | [], ku, ke, _, _, v, e, d, _ => by simp [aevS]
  | r :: A, 0, ke, hk, hr, v, e, d, hd => by
      have hA : A = [] := by
        have : A.length = 0 := by simpa using hk
        simpa using this
      subst hA
      have h := pevS_eq r ke (hr r (by simp)) e d hd
      simp only [aevS, aevalR_cons, aevalR_nil, Nat.zero_add]
      rw [h]
      ring
  | r :: A, ku + 1, ke, hk, hr, v, e, d, hd => by
      have hA : A.length ≤ ku + 1 := by simpa using hk
      have hr' : ∀ s ∈ A, s.length ≤ ke + 1 := fun s hs => hr s (by simp [hs])
      have ih := aevS_eq A ku ke hA hr' v e d hd
      have h := pevS_eq r ke (hr r (by simp)) e d hd
      simp only [aevS, aevalR_cons]
      push_cast
      rw [ih, h]
      field_simp
      ring

/-! ## 4. The power conjugate at `α = 99/100` and the derivatives of its derivative -/

/-- `u x = x ^ (99/100)`. -/
noncomputable def uu (x : ℝ) : ℝ := x ^ ((99 : ℝ) / 100)

/-- `E x = exp (-x ^ (99/100))`. -/
noncomputable def EE (x : ℝ) : ℝ := Real.exp (-(uu x))

/-- The power conjugate `F x = (1 - exp (-x ^ (99/100))) ^ (100/99)`. -/
noncomputable def FF (x : ℝ) : ℝ := (1 - EE x) ^ ((100 : ℝ) / 99)

/-- The derivative of the power conjugate. -/
noncomputable def gg (x : ℝ) : ℝ :=
  x ^ ((99 : ℝ) / 100 - 1) * EE x * (1 - EE x) ^ ((100 : ℝ) / 99 - 1)

lemma uu_pos {x : ℝ} (hx : 0 < x) : 0 < uu x := Real.rpow_pos_of_pos hx _

lemma EE_pos (x : ℝ) : 0 < EE x := Real.exp_pos _

lemma EE_lt_one {x : ℝ} (hx : 0 < x) : EE x < 1 := by
  rw [EE, Real.exp_lt_one_iff]
  linarith [uu_pos hx]

lemma one_sub_EE_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - EE x := by linarith [EE_lt_one hx]

lemma gg_pos {x : ℝ} (hx : 0 < x) : 0 < gg x := by
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos hx _) (EE_pos x)) ?_
  exact Real.rpow_pos_of_pos (one_sub_EE_pos hx) _

lemma hasDerivAt_uu {x : ℝ} (hx : 0 < x) :
    HasDerivAt uu ((99 / 100 : ℝ) * uu x / x) x := by
  have h : HasDerivAt (fun y : ℝ => y ^ ((99 : ℝ) / 100))
      ((99 / 100 : ℝ) * x ^ ((99 : ℝ) / 100 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have e : (99 / 100 : ℝ) * x ^ ((99 : ℝ) / 100 - 1) = (99 / 100 : ℝ) * uu x / x := by
    rw [Real.rpow_sub hx, Real.rpow_one, uu]
    ring
  rw [e] at h
  exact h

lemma hasDerivAt_EE {x : ℝ} (hx : 0 < x) :
    HasDerivAt EE (-((99 / 100 : ℝ) * uu x / x * EE x)) x := by
  have h : HasDerivAt (fun y => Real.exp (-(uu y)))
      (Real.exp (-(uu x)) * (-((99 / 100 : ℝ) * uu x / x))) x := ((hasDerivAt_uu hx).neg).exp
  have e : Real.exp (-(uu x)) * (-((99 / 100 : ℝ) * uu x / x))
      = -((99 / 100 : ℝ) * uu x / x * EE x) := by
    rw [EE]
    ring
  rw [e] at h
  exact h

lemma hasDerivAt_one_sub_EE {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => 1 - EE y) ((99 / 100 : ℝ) * uu x / x * EE x) x := by
  have h := (hasDerivAt_EE hx).const_sub (1 : ℝ)
  simpa using h

/-- The logarithmic-derivative identity for `g = F'`. -/
lemma hasDerivAt_gg {x : ℝ} (hx : 0 < x) :
    HasDerivAt gg (gg x * (((99 : ℝ) / 100 - 1) * (1 - EE x) - (99 / 100 : ℝ) * uu x
      + uu x * EE x) / (x * (1 - EE x))) x := by
  have hE1 : 0 < 1 - EE x := one_sub_EE_pos hx
  have hP : HasDerivAt (fun y : ℝ => y ^ ((99 : ℝ) / 100 - 1))
      (((99 : ℝ) / 100 - 1) * x ^ ((99 : ℝ) / 100 - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hEd := hasDerivAt_EE hx
  have hQ : HasDerivAt (fun y : ℝ => (1 - EE y) ^ ((100 : ℝ) / 99 - 1))
      ((99 / 100 : ℝ) * uu x / x * EE x * ((100 : ℝ) / 99 - 1)
        * (1 - EE x) ^ ((100 : ℝ) / 99 - 1 - 1)) x :=
    (hasDerivAt_one_sub_EE hx).rpow_const (Or.inl (ne_of_gt hE1))
  have hprod := (hP.mul hEd).mul hQ
  have hPx : x ^ ((99 : ℝ) / 100 - 1 - 1) = x ^ ((99 : ℝ) / 100 - 1) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  have hQx : (1 - EE x) ^ ((100 : ℝ) / 99 - 1 - 1)
      = (1 - EE x) ^ ((100 : ℝ) / 99 - 1) / (1 - EE x) := by
    rw [Real.rpow_sub hE1, Real.rpow_one]
  rw [hPx, hQx] at hprod
  refine hprod.congr_deriv ?_
  simp only [gg, Pi.mul_apply]
  field_simp
  ring

lemma hasDerivAt_FF {x : ℝ} (hx : 0 < x) : HasDerivAt FF (gg x) x := by
  have hE1 : 0 < 1 - EE x := one_sub_EE_pos hx
  have h : HasDerivAt (fun y : ℝ => (1 - EE y) ^ ((100 : ℝ) / 99))
      ((99 / 100 : ℝ) * uu x / x * EE x * ((100 : ℝ) / 99)
        * (1 - EE x) ^ ((100 : ℝ) / 99 - 1)) x :=
    (hasDerivAt_one_sub_EE hx).rpow_const (Or.inl (ne_of_gt hE1))
  have hux : uu x / x = x ^ ((99 : ℝ) / 100 - 1) := by
    rw [Real.rpow_sub hx, Real.rpow_one, uu]
  refine h.congr_deriv ?_
  simp only [gg]
  rw [← hux]
  ring

/-! ### The bivariate recurrence -/

/-- One step of the bivariate recurrence
`P_{n+1} = ((α-1)(1-E) - αu + uE) P_n + (1-E) α u (∂_u P_n - E ∂_E P_n) - n (1 - E + α u E) P_n`,
written for the integer arrays `d_n = 100^n P_n` at `α = 99/100`. -/
def dstep (n : ℕ) (A : Arr) : Arr :=
  aadd (aadd (ascale (-1) (mulOneSubE A))
             (aadd (ascale (-99) (mulU A)) (ascale 100 (mulU (mulE A)))))
       (aadd (ascale 99 (mulOneSubE (tt A)))
             (ascale (-(n : ℤ)) (aadd (ascale 100 (mulOneSubE A))
               (ascale 99 (mulU (mulE A))))))

/-- The coefficient arrays of the recurrence, `dArr n = 100^n P_n`. -/
def dArr : ℕ → Arr
  | 0 => [[1]]
  | n + 1 => dstep n (dArr n)

lemma aevalR_dstep (n : ℕ) (A : Arr) (u E : ℝ) :
    aevalR (dstep n A) u E
      = (-(1 - E) - 99 * u + 100 * (u * E)) * aevalR A u E
        + 99 * (1 - E) * aevalR (tt A) u E
        - (n : ℝ) * (100 * (1 - E) + 99 * (u * E)) * aevalR A u E := by
  simp only [dstep, aevalR_aadd, aevalR_ascale, aevalR_mulU, aevalR_mulE, aevalR_mulOneSubE]
  push_cast
  ring

lemma aevalR_dArr_zero (u E : ℝ) : aevalR (dArr 0) u E = 1 := by
  simp [dArr]

/-- The derivative of the `n`-th term of the representation is the `(n+1)`-st term. -/
lemma hasDerivAt_repr (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => gg y * aevalR (dArr n) (uu y) (EE y)
        / ((100 : ℝ) ^ n * (y * (1 - EE y)) ^ n))
      (gg x * aevalR (dArr (n + 1)) (uu x) (EE x)
        / ((100 : ℝ) ^ (n + 1) * (x * (1 - EE x)) ^ (n + 1))) x := by
  have hE1 : 0 < 1 - EE x := one_sub_EE_pos hx
  have hDpos : 0 < x * (1 - EE x) := mul_pos hx hE1
  have hDn : (0 : ℝ) < (x * (1 - EE x)) ^ n := pow_pos hDpos n
  have hCn : (0 : ℝ) < (100 : ℝ) ^ n := by positivity
  -- derivative of `D y = y (1 - E y)`
  have hDd : HasDerivAt (fun y : ℝ => y * (1 - EE y))
      ((1 - EE x) + (99 / 100 : ℝ) * (uu x * EE x)) x := by
    have h := (hasDerivAt_id' (x := x)).mul (hasDerivAt_one_sub_EE hx)
    refine h.congr_deriv ?_
    field_simp
  -- derivative of the polynomial part
  have hQd : HasDerivAt (fun y : ℝ => aevalR (dArr n) (uu y) (EE y))
      ((99 / 100 : ℝ) / x * aevalR (tt (dArr n)) (uu x) (EE x)) x := by
    have h := hasDerivAt_aevalR (dArr n) (hasDerivAt_uu hx) (hasDerivAt_EE hx)
    refine h.congr_deriv ?_
    rw [aevalR_tt]
    field_simp
    ring
  have hNd := (hasDerivAt_gg hx).mul hQd
  have hpow := hDd.pow n
  have hMd := hpow.const_mul ((100 : ℝ) ^ n)
  have hMne : (100 : ℝ) ^ n * (x * (1 - EE x)) ^ n ≠ 0 := by positivity
  have hdiv := hNd.div hMd hMne
  refine hdiv.congr_deriv ?_
  have hsub : (n : ℝ) * (x * (1 - EE x)) ^ (n - 1)
      = (n : ℝ) * (x * (1 - EE x)) ^ n / (x * (1 - EE x)) := by
    cases n with
    | zero => simp
    | succ k =>
        rw [Nat.add_sub_cancel, pow_succ]
        field_simp
  rw [hsub, dArr, aevalR_dstep, pow_succ, pow_succ]
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

/-- **The representation theorem.**  For `x > 0` the `n`-th derivative of `g = F'` equals
`g(x) P_n(u, E) / (x (1-E))^n` with `P_n = dArr n / 100^n`. -/
theorem iteratedDeriv_gg (n : ℕ) : ∀ x : ℝ, 0 < x →
    iteratedDeriv n gg x
      = gg x * aevalR (dArr n) (uu x) (EE x) / ((100 : ℝ) ^ n * (x * (1 - EE x)) ^ n) := by
  induction n with
  | zero =>
      intro x _
      rw [iteratedDeriv_zero, aevalR_dArr_zero]
      norm_num
  | succ n ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv n gg =ᶠ[𝓝 x] (fun y : ℝ => gg y * aevalR (dArr n) (uu y) (EE y)
          / ((100 : ℝ) ^ n * (y * (1 - EE y)) ^ n)) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)] with y hy
        exact ih y hy
      rw [heq.deriv_eq]
      exact (hasDerivAt_repr n hx).deriv

/-! ## 5. Rational brackets for `6 ^ (99/100)` and `exp (-6 ^ (99/100))` -/

/-- The partial sums of the exponential series at `-y`. -/
noncomputable def expSum (M : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * y ^ k / (k ! : ℝ)

lemma expSum_zero_right (M : ℕ) : expSum (M + 1) 0 = 1 := by
  induction M with
  | zero => norm_num [expSum]
  | succ M ih =>
      have h : expSum (M + 2) 0
          = expSum (M + 1) 0 + (-1 : ℝ) ^ (M + 1) * (0 : ℝ) ^ (M + 1) / ((M + 1)! : ℝ) := by
        simp only [expSum, Finset.sum_range_succ]
      rw [h, ih]
      simp

lemma hasDerivAt_expSum : ∀ (M : ℕ) (y : ℝ), HasDerivAt (expSum (M + 1)) (-(expSum M y)) y := by
  intro M
  induction M with
  | zero =>
      intro y
      have h : expSum 1 = fun _ : ℝ => (1 : ℝ) := by
        funext z
        simp [expSum]
      rw [h]
      simpa [expSum] using hasDerivAt_const y (1 : ℝ)
  | succ M ih =>
      intro y
      have hterm : HasDerivAt (fun z : ℝ => (-1 : ℝ) ^ (M + 1) * z ^ (M + 1) / ((M + 1)! : ℝ))
          ((-1 : ℝ) ^ (M + 1) * y ^ M / (M ! : ℝ)) y := by
        have h := ((hasDerivAt_pow (M + 1) y).const_mul ((-1 : ℝ) ^ (M + 1))).div_const
          (((M + 1)! : ℝ))
        refine h.congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      have hsplit : expSum (M + 2)
          = fun z : ℝ => expSum (M + 1) z + (-1 : ℝ) ^ (M + 1) * z ^ (M + 1) / ((M + 1)! : ℝ) := by
        funext z
        simp only [expSum, Finset.sum_range_succ]
      rw [hsplit]
      have h := (ih y).add hterm
      refine h.congr_deriv ?_
      have he : expSum (M + 1) y = expSum M y + (-1 : ℝ) ^ M * y ^ M / (M ! : ℝ) := by
        simp only [expSum, Finset.sum_range_succ]
      rw [he, pow_succ]
      ring

/-- For `y ≥ 0` an even number of terms of the alternating series bounds `exp (-y)` from
above when the index is even. -/
lemma exp_neg_le_expSum {M : ℕ} (hM : Even M) {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ expSum (M + 1) y := by
  have hG : ∀ z ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun w => Real.exp w * expSum (M + 1) w)
        (Real.exp z * ((-1 : ℝ) ^ M * z ^ M / (M ! : ℝ))) z := by
    intro z _
    have h1 := (Real.hasDerivAt_exp z).mul (hasDerivAt_expSum M z)
    refine h1.congr_deriv ?_
    have he : expSum (M + 1) z = expSum M z + (-1 : ℝ) ^ M * z ^ M / (M ! : ℝ) := by
      simp only [expSum, Finset.sum_range_succ]
    simp only [he]
    ring
  have hint : IntervalIntegrable
      (fun z : ℝ => Real.exp z * ((-1 : ℝ) ^ M * z ^ M / (M ! : ℝ))) volume 0 y := by
    apply ContinuousOn.intervalIntegrable
    exact (Real.continuous_exp.mul
      ((continuous_const.mul (continuous_pow M)).div_const _)).continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..y, Real.exp z * ((-1 : ℝ) ^ M * z ^ M / (M ! : ℝ)) := by
    apply intervalIntegral.integral_nonneg hy
    intro z hz
    rw [hM.neg_one_pow]
    have : (0 : ℝ) ≤ z ^ M := pow_nonneg hz.1 M
    positivity
  rw [expSum_zero_right] at hFTC
  simp only [Real.exp_zero, mul_one] at hFTC
  have h1 : 1 ≤ Real.exp y * expSum (M + 1) y := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-y)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add] at h2
  simpa using h2

/-- For `y ≥ 0` an odd index gives a lower bound for `exp (-y)`. -/
lemma expSum_le_exp_neg {M : ℕ} (hM : Odd M) {y : ℝ} (hy : 0 ≤ y) :
    expSum (M + 1) y ≤ Real.exp (-y) := by
  have hG : ∀ z ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun w => Real.exp w * expSum (M + 1) w)
        (Real.exp z * ((-1 : ℝ) ^ M * z ^ M / (M ! : ℝ))) z := by
    intro z _
    have h1 := (Real.hasDerivAt_exp z).mul (hasDerivAt_expSum M z)
    refine h1.congr_deriv ?_
    have he : expSum (M + 1) z = expSum M z + (-1 : ℝ) ^ M * z ^ M / (M ! : ℝ) := by
      simp only [expSum, Finset.sum_range_succ]
    simp only [he]
    ring
  have hint : IntervalIntegrable
      (fun z : ℝ => Real.exp z * ((-1 : ℝ) ^ M * z ^ M / (M ! : ℝ))) volume 0 y := by
    apply ContinuousOn.intervalIntegrable
    exact (Real.continuous_exp.mul
      ((continuous_const.mul (continuous_pow M)).div_const _)).continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  have hnp : (∫ z in (0 : ℝ)..y, Real.exp z * ((-1 : ℝ) ^ M * z ^ M / (M ! : ℝ))) ≤ 0 := by
    have h : 0 ≤ ∫ z in (0 : ℝ)..y, -(Real.exp z * ((-1 : ℝ) ^ M * z ^ M / (M ! : ℝ))) := by
      apply intervalIntegral.integral_nonneg hy
      intro z hz
      rw [hM.neg_one_pow]
      have : (0 : ℝ) ≤ z ^ M := pow_nonneg hz.1 M
      have hez : (0 : ℝ) < Real.exp z := Real.exp_pos z
      have hfac : (0 : ℝ) < (M ! : ℝ) := by positivity
      rw [neg_nonneg]
      apply mul_nonpos_of_nonneg_of_nonpos hez.le
      apply div_nonpos_of_nonpos_of_nonneg _ hfac.le
      linarith
    rw [intervalIntegral.integral_neg] at h
    linarith
  rw [expSum_zero_right] at hFTC
  simp only [Real.exp_zero, mul_one] at hFTC
  have h1 : Real.exp y * expSum (M + 1) y ≤ 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-y)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add] at h2
  simpa using h2

/-- `u = 6 ^ (99/100)` raised to the hundredth power is `6 ^ 99`. -/
lemma uu_six_pow : (uu 6) ^ (100 : ℕ) = (6 : ℝ) ^ (99 : ℕ) := by
  rw [uu, ← Real.rpow_natCast ((6 : ℝ) ^ ((99 : ℝ) / 100)) 100,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (6 : ℝ) 99]
  norm_num

lemma uu_six_lower : (5893451825851453632 : ℝ) / 10 ^ 18 ≤ uu 6 := by
  refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (uu_pos (by norm_num)).le ?_
  rw [uu_six_pow, div_pow, div_le_iff₀ (by positivity)]
  norm_num

lemma uu_six_upper : uu 6 ≤ (5893451825851453633 : ℝ) / 10 ^ 18 := by
  refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by positivity) ?_
  rw [uu_six_pow, div_pow, le_div_iff₀ (by positivity)]
  norm_num

set_option maxHeartbeats 1000000 in
lemma EE_six_upper : EE 6 ≤ (2757442040675713 : ℝ) / 10 ^ 18 := by
  have h1 : EE 6 ≤ Real.exp (-((5893451825851453632 : ℝ) / 10 ^ 18)) := by
    rw [EE]
    exact Real.exp_le_exp.mpr (by linarith [uu_six_lower])
  have h2 : Real.exp (-((5893451825851453632 : ℝ) / 10 ^ 18))
      ≤ expSum 45 ((5893451825851453632 : ℝ) / 10 ^ 18) :=
    exp_neg_le_expSum (M := 44) (by decide) (by norm_num)
  have h3 : expSum 45 ((5893451825851453632 : ℝ) / 10 ^ 18)
      ≤ (2757442040675713 : ℝ) / 10 ^ 18 := by
    simp only [expSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  linarith

set_option maxHeartbeats 1000000 in
lemma EE_six_lower : (2757442040675712 : ℝ) / 10 ^ 18 ≤ EE 6 := by
  have h1 : Real.exp (-((5893451825851453633 : ℝ) / 10 ^ 18)) ≤ EE 6 := by
    rw [EE]
    exact Real.exp_le_exp.mpr (by linarith [uu_six_upper])
  have h2 : expSum 46 ((5893451825851453633 : ℝ) / 10 ^ 18)
      ≤ Real.exp (-((5893451825851453633 : ℝ) / 10 ^ 18)) :=
    expSum_le_exp_neg (M := 45) (by decide) (by norm_num)
  have h3 : (2757442040675712 : ℝ) / 10 ^ 18
      ≤ expSum 46 ((5893451825851453633 : ℝ) / 10 ^ 18) := by
    simp only [expSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  linarith

/-! ## 6. The witness and the conclusion -/

/-- The nine-component integer witness vector. -/
def qv : ℕ → ℤ
  | 0 => 852199
  | 1 => -4510403
  | 2 => 10119388
  | 3 => -12519083
  | 4 => 9297539
  | 5 => -4222871
  | 6 => 1139434
  | 7 => -166202
  | 8 => 10000
  | _ => 0

/-- The `(i,j)` contribution to the cleared Hankel form. -/
def wpair (i j : ℕ) : Arr :=
  ascale (qv i * qv j * (-1) ^ (i + j) * 100 ^ (16 - (i + j)) * 6 ^ (16 - (i + j)))
    (mulOneSubEp (16 - (i + j)) (dArr (i + j)))

def wrow (i : ℕ) : ℕ → Arr
  | 0 => wpair i 0
  | j + 1 => aadd (wpair i (j + 1)) (wrow i j)

def wtot : ℕ → Arr
  | 0 => wrow 0 8
  | i + 1 => aadd (wrow (i + 1) 8) (wtot i)

/-- The cleared Hankel form as a single bivariate integer polynomial. -/
def Wfull : Arr := wtot 8

lemma aevalR_wrow (i j : ℕ) (u E : ℝ) :
    aevalR (wrow i j) u E = ∑ l ∈ Finset.range (j + 1), aevalR (wpair i l) u E := by
  induction j with
  | zero => simp [wrow]
  | succ j ih =>
      rw [wrow, aevalR_aadd, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      ring

lemma aevalR_wtot (i : ℕ) (u E : ℝ) :
    aevalR (wtot i) u E
      = ∑ l ∈ Finset.range (i + 1), ∑ m ∈ Finset.range 9, aevalR (wpair l m) u E := by
  induction i with
  | zero => simp [wtot, aevalR_wrow]
  | succ i ih =>
      rw [wtot, aevalR_aadd, aevalR_wrow, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      ring

lemma aevalR_Wfull (u E : ℝ) :
    aevalR Wfull u E = ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9, aevalR (wpair i j) u E := by
  rw [Wfull, aevalR_wtot]

/-- Each term of the Hankel form, after clearing the positive factor
`g(6) / (100^16 (6(1-E))^16)`. -/
lemma wpair_eval (i j : ℕ) (hij : i + j ≤ 16) :
    (qv i : ℝ) * (qv j : ℝ) * (-1 : ℝ) ^ (i + j)
        * (gg 6 * aevalR (dArr (i + j)) (uu 6) (EE 6)
          / ((100 : ℝ) ^ (i + j) * (6 * (1 - EE 6)) ^ (i + j)))
      = gg 6 / ((100 : ℝ) ^ 16 * (6 * (1 - EE 6)) ^ 16)
        * aevalR (wpair i j) (uu 6) (EE 6) := by
  have hE1 : (0 : ℝ) < 1 - EE 6 := one_sub_EE_pos (by norm_num)
  have h100 : (100 : ℝ) ^ (16 - (i + j)) * (100 : ℝ) ^ (i + j) = (100 : ℝ) ^ 16 := by
    rw [← pow_add]
    congr 1
    omega
  have h6 : (6 : ℝ) ^ (16 - (i + j)) * (6 : ℝ) ^ (i + j) = (6 : ℝ) ^ 16 := by
    rw [← pow_add]
    congr 1
    omega
  have hEp : (1 - EE 6) ^ (16 - (i + j)) * (1 - EE 6) ^ (i + j) = (1 - EE 6) ^ 16 := by
    rw [← pow_add]
    congr 1
    omega
  rw [wpair, aevalR_ascale, aevalR_mulOneSubEp]
  push_cast
  rw [mul_pow, mul_pow, ← h100, ← h6, ← hEp]
  have hne1 : ((100 : ℝ) ^ (16 - (i + j))) ≠ 0 := by positivity
  have hne2 : ((100 : ℝ) ^ (i + j)) ≠ 0 := by positivity
  have hne3 : ((6 : ℝ) ^ (16 - (i + j))) ≠ 0 := by positivity
  have hne4 : ((6 : ℝ) ^ (i + j)) ≠ 0 := by positivity
  have hne5 : ((1 - EE 6) ^ (16 - (i + j))) ≠ 0 := by positivity
  have hne6 : ((1 - EE 6) ^ (i + j)) ≠ 0 := by positivity
  field_simp

lemma iteratedDeriv_FF_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (n + 1) FF x = iteratedDeriv n gg x := by
  rw [iteratedDeriv_succ']
  have he : deriv FF =ᶠ[𝓝 x] gg := by
    filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)] with y hy
    exact (hasDerivAt_FF hy).deriv
  exact (he.iteratedDeriv n).eq_of_nhds

/-! ### The exact rational sign evaluation -/

def uhiZ : ℤ := 5893451825851453633
def uloZ : ℤ := 5893451825851453632
def EhiZ : ℤ := 2757442040675713
def EloZ : ℤ := 2757442040675712
def denZ : ℤ := 10 ^ 18

set_option maxHeartbeats 2000000 in
/-- The cleared Hankel form, outward rounded, is a negative integer after scaling by
`(10^18)^48`.  Checked in exact integer arithmetic by the kernel. -/
lemma finalCert_neg :
    aevS 16 32 (apos Wfull) uhiZ EhiZ denZ - aevS 16 32 (aneg Wfull) uloZ EloZ denZ < 0 := by
  decide

set_option maxHeartbeats 1000000 in
lemma aevalR_Wfull_neg : aevalR Wfull (uu 6) (EE 6) < 0 := by
  have hd : ((denZ : ℤ) : ℝ) ≠ 0 := by norm_num [denZ]
  have hlen1 : (apos Wfull).length ≤ 16 + 1 := by decide
  have hlen2 : (aneg Wfull).length ≤ 16 + 1 := by decide
  have hrow1 : ∀ r ∈ apos Wfull, r.length ≤ 32 + 1 := by decide
  have hrow2 : ∀ r ∈ aneg Wfull, r.length ≤ 32 + 1 := by decide
  have h1 := aevS_eq (apos Wfull) 16 32 hlen1 hrow1 uhiZ EhiZ denZ hd
  have h2 := aevS_eq (aneg Wfull) 16 32 hlen2 hrow2 uloZ EloZ denZ hd
  have hneg : ((aevS 16 32 (apos Wfull) uhiZ EhiZ denZ : ℤ) : ℝ)
      - ((aevS 16 32 (aneg Wfull) uloZ EloZ denZ : ℤ) : ℝ) < 0 := by
    have h := finalCert_neg
    have : ((aevS 16 32 (apos Wfull) uhiZ EhiZ denZ
        - aevS 16 32 (aneg Wfull) uloZ EloZ denZ : ℤ) : ℝ) < 0 := by exact_mod_cast h
    push_cast at this
    linarith
  rw [h1, h2] at hneg
  have hdpos : (0 : ℝ) < ((denZ : ℤ) : ℝ) ^ (16 + 32) := by
    have : (0 : ℝ) < ((denZ : ℤ) : ℝ) := by norm_num [denZ]
    positivity
  have hcorner : aevalR (apos Wfull) (((uhiZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ))
        (((EhiZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ))
      - aevalR (aneg Wfull) (((uloZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ))
        (((EloZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ)) < 0 := by
    by_contra hcon
    rw [not_lt] at hcon
    rw [← mul_sub] at hneg
    linarith [mul_nonneg hdpos.le hcon]
  have hbox := aevalR_le_corner Wfull
    (u := uu 6) (E := EE 6)
    (ul := ((uloZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ)) (uh := ((uhiZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ))
    (El := ((EloZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ)) (Eh := ((EhiZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ))
    (by norm_num [uloZ, denZ]) (by norm_num [EloZ, denZ])
    (by rw [show (((uloZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ))
          = (5893451825851453632 : ℝ) / 10 ^ 18 by norm_num [uloZ, denZ]]
        exact uu_six_lower)
    (by rw [show (((uhiZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ))
          = (5893451825851453633 : ℝ) / 10 ^ 18 by norm_num [uhiZ, denZ]]
        exact uu_six_upper)
    (by rw [show (((EloZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ))
          = (2757442040675712 : ℝ) / 10 ^ 18 by norm_num [EloZ, denZ]]
        exact EE_six_lower)
    (by rw [show (((EhiZ : ℤ) : ℝ) / ((denZ : ℤ) : ℝ))
          = (2757442040675713 : ℝ) / 10 ^ 18 by norm_num [EhiZ, denZ]]
        exact EE_six_upper)
  linarith

/-! ### The refutation -/

set_option maxHeartbeats 1000000 in
/-- **The power conjugate of `1 - exp (-x)` at `α = 99/100` is not a Bernstein function.** -/
theorem not_isBernsteinFunction_FF : ¬ IsBernsteinFunction FF := by
  intro hF
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hhank := hankel_nonneg hF h6 8 (fun i => (qv i : ℝ))
  have h9 : (8 : ℕ) + 1 = 9 := by norm_num
  rw [h9] at hhank
  have hform : ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
      (qv i : ℝ) * (qv j : ℝ) * (-1 : ℝ) ^ (i + j) * iteratedDeriv (i + j + 1) FF 6
      = gg 6 / ((100 : ℝ) ^ 16 * (6 * (1 - EE 6)) ^ 16) * aevalR Wfull (uu 6) (EE 6) := by
    rw [aevalR_Wfull, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' : i ≤ 8 := Nat.lt_succ_iff.mp (by simpa using Finset.mem_range.mp hi)
    have hj' : j ≤ 8 := Nat.lt_succ_iff.mp (by simpa using Finset.mem_range.mp hj)
    rw [iteratedDeriv_FF_succ (i + j) h6, iteratedDeriv_gg (i + j) 6 h6]
    exact wpair_eval i j (by omega)
  rw [hform] at hhank
  have hG : 0 < gg 6 := gg_pos h6
  have hden : (0 : ℝ) < (100 : ℝ) ^ 16 * (6 * (1 - EE 6)) ^ 16 := by
    have := one_sub_EE_pos h6
    positivity
  have hc : 0 < gg 6 / ((100 : ℝ) ^ 16 * (6 * (1 - EE 6)) ^ 16) := div_pos hG hden
  linarith [mul_neg_of_pos_of_neg hc aevalR_Wfull_neg]

/-- **Negative answer to the open question of Batty–Gomilko–Tomilov, Adv. Math. 308 (2017),
p. 910 (following Proposition 3.3(2)):** power conjugation does not preserve Bernstein functions
throughout `α ∈ (1/2, 1)`.  Explicitly, `f x = 1 - exp (-x)` is a Bernstein function while its
power conjugate at `α = 99/100` is not. -/
theorem bgt_power_conjugation_fails :
    IsBernsteinFunction (fun x : ℝ => 1 - Real.exp (-x)) ∧
      ¬ IsBernsteinFunction
        (fun x : ℝ => (1 - Real.exp (-(x ^ ((99 : ℝ) / 100)))) ^ ((100 : ℝ) / 99)) := by
  refine ⟨isBernsteinFunction_oneSubExp, ?_⟩
  have heq : (fun x : ℝ => (1 - Real.exp (-(x ^ ((99 : ℝ) / 100)))) ^ ((100 : ℝ) / 99)) = FF := by
    funext x
    simp only [FF, EE, uu]
  rw [heq]
  exact not_isBernsteinFunction_FF

/-- The negative answer to the open question of Batty, Gomilko and Tomilov, stated as an
existential over the exponent range `(1/2, 1)`. -/
theorem exists_bernstein_power_conjugate_not_bernstein :
    ∃ α : ℝ, 1 / 2 < α ∧ α < 1 ∧ ∃ f : ℝ → ℝ, IsBernsteinFunction f ∧
      ¬ IsBernsteinFunction (fun x : ℝ => f (x ^ α) ^ (1 / α)) := by
  refine ⟨(99 : ℝ) / 100, by norm_num, by norm_num, fun x : ℝ => 1 - Real.exp (-x),
    isBernsteinFunction_oneSubExp, ?_⟩
  have heq : (fun x : ℝ => (1 - Real.exp (-(x ^ ((99 : ℝ) / 100)))) ^ (1 / ((99 : ℝ) / 100)))
      = FF := by
    funext x
    simp only [FF, EE, uu]
    norm_num
  rw [show (fun x : ℝ => (fun y : ℝ => 1 - Real.exp (-y)) (x ^ ((99 : ℝ) / 100))
      ^ (1 / ((99 : ℝ) / 100))) = FF from heq]
  exact not_isBernsteinFunction_FF

end PowerConjugationObstruction
end CauchyStieltjesUniversalPairs
