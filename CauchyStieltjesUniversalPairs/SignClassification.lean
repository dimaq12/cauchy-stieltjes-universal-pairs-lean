/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Generalised binomial coefficients and the sign classification of the power-law test

Let `α₁, α₂ > 0` and `N = α₁ + α₂`.  The *power-law test* for the pair `(α₁, α₂)` compares the
product of two generalised Cauchy–Stieltjes transforms of the homogeneous densities
`|s|^{a-1} 1_{s<0}` and `t^{b-1} 1_{t>0}` with a homogeneous candidate density of degree
`a + b - 1`.  Matching real and imaginary parts produces two coefficients whose signs are
governed by the three numbers `sin (π a)`, `sin (π b)` and `sin (π (a+b))`, while the
polynomial freedom available from a uniqueness theorem modulo polynomials of degree
`< N - 1` restricts the usable exponents to `a + b > ⌈N - 1⌉`.  The pair `(α₁, α₂)` is
therefore *not obstructed by the power-law test* exactly when

```
∀ a b, 0 < a < α₁, 0 < b < α₂, ⌈N-1⌉ < a + b →
  0 ≤ sin (π a) * sin (π (a+b)) ∧ 0 ≤ sin (π b) * sin (π (a+b)),
```

which is the predicate `PowerLawSafe` below.

The main result `powerLawSafe_iff` identifies this set of pairs with the explicit,
decidable description

```
α₁ + α₂ ≤ 1  ∨  ∃ m₁ m₂ ≥ 1, 2 m₁ - 1 < α₁ ≤ 2 m₁ ∧ 2 m₂ - 1 < α₂ ≤ 2 m₂
                              ∧ (2 m₁ - α₁) + (2 m₂ - α₂) < 1,
```

the union of the region below the line `α₁ + α₂ = 1` with the *corner triangles* attached to
the even lattice `(2ℕ₊)²`.  Thus apart from the region `N ≤ 1` only the corner triangles
survive the power-law test, and the even lattice is their common corner.

The file also develops the generalised binomial coefficient `gbinom r k` for a real upper
index, the alternating-sum identity
`∑_{j ≤ D} (-1)^j C(r, j) = (-1)^D C(r-1, D)`
which is the combinatorial content of the residue computation at a corner, and the two corner
sign lemmas: `C(2m₁ - δ₁ - 2, 2m₁ + 2m₂ - 2) > 0` for `0 < δ₁ < 1` (the parity count
`2m₁ - 2` positive against `2m₂` negative factors) and its vanishing at `δ₁ = 0`, which is
exactly why the even lattice itself is not eliminated.
-/

namespace CauchyStieltjesUniversalPairs.SignClassification

open Real Finset

/-! ## The generalised binomial coefficient -/

/-- The generalised binomial coefficient `C(r, k) = r (r-1) ⋯ (r-k+1) / k!` with a real upper
index `r` and a natural lower index `k`. -/
noncomputable def gbinom (r : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ range k, (r - j)) / (Nat.factorial k : ℝ)

@[simp] lemma gbinom_zero (r : ℝ) : gbinom r 0 = 1 := by
  simp [gbinom]

/-- Shifting the top of a falling factorial: `r (r-1) ⋯ (r-k) = r · (r-1) ⋯ (r-k)`. -/
lemma prod_range_succ_sub (r : ℝ) (k : ℕ) :
    ∏ j ∈ range (k + 1), (r - j) = r * ∏ j ∈ range k, (r - 1 - j) := by
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, sub_zero]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Pascal's rule for the generalised binomial coefficient. -/
lemma gbinom_succ (r : ℝ) (k : ℕ) :
    gbinom r (k + 1) = gbinom (r - 1) (k + 1) + gbinom (r - 1) k := by
  unfold gbinom
  rw [prod_range_succ_sub r k, Finset.prod_range_succ]
  have hfac : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  field_simp
  ring

/-- **Alternating-sum identity.**  `∑_{j ≤ D} (-1)^j C(r, j) = (-1)^D C(r-1, D)`. -/
theorem gbinom_alt_sum (r : ℝ) (D : ℕ) :
    ∑ j ∈ range (D + 1), (-1 : ℝ) ^ j * gbinom r j = (-1 : ℝ) ^ D * gbinom (r - 1) D := by
  induction D with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, gbinom_succ r n, pow_succ]
      ring

/-! ## The corner sign lemmas -/

/-- **Corner sign lemma.**  At a corner triangle `α₁ = 2m₁ - δ₁` with `0 < δ₁ < 1` the
residue coefficient `C(α₁ - 2, 2m₁ + 2m₂ - 2)` is strictly positive: the falling factorial has
`2m₁ - 2` positive factors and `2m₂` negative ones, and `2m₂` is even. -/
theorem gbinom_corner_pos {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {δ₁ : ℝ}
    (h₀ : 0 < δ₁) (h₁ : δ₁ < 1) :
    0 < gbinom (2 * (m₁ : ℝ) - δ₁ - 2) (2 * m₁ + 2 * m₂ - 2) := by
  obtain ⟨p, rfl⟩ : ∃ p, m₁ = p + 1 := ⟨m₁ - 1, by omega⟩
  have hD : 2 * (p + 1) + 2 * m₂ - 2 = 2 * p + 2 * m₂ := by omega
  rw [hD]
  unfold gbinom
  refine div_pos ?_ (by exact_mod_cast Nat.factorial_pos (2 * p + 2 * m₂))
  rw [Finset.prod_range_add]
  refine mul_pos ?_ ?_
  · refine Finset.prod_pos fun j hj => ?_
    have hjlt : j < 2 * p := Finset.mem_range.1 hj
    have : (j : ℝ) + 1 ≤ 2 * (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjlt
    push_cast
    linarith
  · have hrw : ∀ i ∈ range (2 * m₂),
        2 * (((p + 1 : ℕ)) : ℝ) - δ₁ - 2 - ((2 * p + i : ℕ) : ℝ) = (-1) * (δ₁ + i) := by
      intro i _
      push_cast
      ring
    rw [Finset.prod_congr rfl hrw, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
    have hsign : ((-1 : ℝ)) ^ (2 * m₂) = 1 :=
      Even.neg_one_pow (Nat.even_iff.2 (by omega))
    rw [hsign, one_mul]
    refine Finset.prod_pos fun i _ => ?_
    positivity

/-- **Corner degeneracy.**  On the even lattice itself (`δ₁ = 0`) the same coefficient
vanishes, which is why the power-law/residue test does not eliminate `(2ℕ₊)²`. -/
theorem gbinom_corner_eq_zero {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    gbinom (2 * (m₁ : ℝ) - 2) (2 * m₁ + 2 * m₂ - 2) = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, m₁ = p + 1 := ⟨m₁ - 1, by omega⟩
  have hD : 2 * (p + 1) + 2 * m₂ - 2 = 2 * p + 2 * m₂ := by omega
  rw [hD]
  unfold gbinom
  rw [Finset.prod_eq_zero (i := 2 * p) (Finset.mem_range.2 (by omega)), zero_div]
  push_cast
  ring

/-! ## Sign of `sin (π x)` on unit windows -/

/-- `sin (π (k + t)) = (-1)^k sin (π t)` for a natural `k`. -/
lemma sin_pi_mul_natCast_add (k : ℕ) (t : ℝ) :
    Real.sin (π * (k + t)) = (-1 : ℝ) ^ k * Real.sin (π * t) := by
  induction k with
  | zero => simp
  | succ n ih =>
      have hrw : π * (((n + 1 : ℕ) : ℝ) + t) = π * ((n : ℝ) + t) + π := by
        push_cast
        ring
      rw [hrw, Real.sin_add_pi, ih, pow_succ]
      ring

/-- On the window `(k, k+1)` the sign of `sin (π x)` is `(-1)^k`. -/
lemma sign_sin_pi_mul (k : ℕ) {x : ℝ} (h1 : (k : ℝ) < x) (h2 : x < (k : ℝ) + 1) :
    0 < (-1 : ℝ) ^ k * Real.sin (π * x) := by
  have hs : 0 < Real.sin (π * (x - k)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) ?_
    nlinarith [Real.pi_pos]
  have hr : (k : ℝ) + (x - k) = x := by ring
  have key := sin_pi_mul_natCast_add k (x - (k : ℝ))
  rw [hr] at key
  have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
  rw [key, ← mul_assoc, hsq, one_mul]
  exact hs

/-- On an odd window `(2j+1, 2j+2)` the sine is negative. -/
lemma sin_pi_mul_neg_of_odd_window {j : ℕ} {x : ℝ} (h1 : 2 * (j : ℝ) + 1 < x)
    (h2 : x < 2 * (j : ℝ) + 2) : Real.sin (π * x) < 0 := by
  have hkey := sign_sin_pi_mul (2 * j + 1) (x := x) (by push_cast; linarith)
    (by push_cast; linarith)
  rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))] at hkey
  linarith

/-- A sign comparison: if `(-1)^j u > 0`, `(-1)^k v > 0` and `u v ≥ 0`, then `j` and `k`
have the same parity. -/
lemma neg_one_pow_eq_of_mul_nonneg {j k : ℕ} {u v : ℝ} (hu : 0 < (-1 : ℝ) ^ j * u)
    (hv : 0 < (-1 : ℝ) ^ k * v) (huv : 0 ≤ u * v) : (-1 : ℝ) ^ j = (-1 : ℝ) ^ k := by
  have hj' : (-1 : ℝ) ^ j = 1 ∨ (-1 : ℝ) ^ j = -1 := by
    rcases Nat.even_or_odd j with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have hk' : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
    rcases Nat.even_or_odd k with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  rcases hj' with hj' | hj' <;> rcases hk' with hk' | hk'
  · rw [hj', hk']
  · exfalso; rw [hj'] at hu; rw [hk'] at hv; nlinarith
  · exfalso; rw [hj'] at hu; rw [hk'] at hv; nlinarith
  · rw [hj', hk']

/-- Every positive real lies in a unique window `(k, k+1]` with `k : ℕ`. -/
lemma exists_unitInterval_index {x : ℝ} (hx : 0 < x) :
    ∃ k : ℕ, (k : ℝ) < x ∧ x ≤ (k : ℝ) + 1 := by
  have hpos : 0 < ⌈x⌉ := Int.ceil_pos.2 hx
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ⌈x⌉ := ⟨(⌈x⌉).toNat, Int.toNat_of_nonneg hpos.le⟩
  have hn1 : 1 ≤ n := by
    have : (1 : ℤ) ≤ (n : ℤ) := by rw [hn]; omega
    exact_mod_cast this
  refine ⟨n - 1, ?_, ?_⟩
  · have hlt : ((⌈x⌉ : ℤ) : ℝ) < x + 1 := Int.ceil_lt_add_one x
    rw [← hn] at hlt
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : (1 : ℕ) ≤ n := hn1
      push_cast [Nat.cast_sub this]
      ring
    rw [hcast]
    push_cast at hlt
    linarith
  · have hle : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
    rw [← hn] at hle
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : (1 : ℕ) ≤ n := hn1
      push_cast [Nat.cast_sub this]
      ring
    rw [hcast]
    push_cast at hle
    linarith

/-! ## The power-law predicate -/

/-- `PowerLawSafe α₁ α₂` says that no homogeneous (power-law) test density obstructs the pair
`(α₁, α₂)`: for every admissible exponent pair `0 < a < α₁`, `0 < b < α₂` with
`a + b > ⌈α₁ + α₂ - 1⌉` both matching coefficients come out with a nonnegative sign. -/
def PowerLawSafe (α₁ α₂ : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < α₁ → 0 < b → b < α₂ → ((⌈α₁ + α₂ - 1⌉ : ℤ) : ℝ) < a + b →
    0 ≤ Real.sin (π * a) * Real.sin (π * (a + b)) ∧
      0 ≤ Real.sin (π * b) * Real.sin (π * (a + b))

/-- The predicate is symmetric in the two orders. -/
theorem powerLawSafe_comm {α₁ α₂ : ℝ} (h : PowerLawSafe α₁ α₂) : PowerLawSafe α₂ α₁ := by
  intro a b ha0 haα hb0 hbα hceil
  have hceil' : ((⌈α₁ + α₂ - 1⌉ : ℤ) : ℝ) < b + a := by
    rw [add_comm α₁ α₂]
    rw [add_comm b a]
    exact hceil
  obtain ⟨hA, hB⟩ := h b a hb0 hbα ha0 haα hceil'
  rw [add_comm b a] at hA hB
  exact ⟨hB, hA⟩

/-- From `PowerLawSafe` one reads off, for the window `(k, k+1]` containing `α₁`, both the
parity of `k` (it agrees with that of `m = ⌈α₁ + α₂ - 1⌉`) and the location of the window
(`α₂ ≤ m - k` as soon as `k ≥ 1`). -/
theorem neg_one_pow_eq_and_le_of_powerLawSafe {α₁ α₂ : ℝ} (h₂ : 0 < α₂)
    (hsafe : PowerLawSafe α₁ α₂) {m k : ℕ} (hm : (m : ℤ) = ⌈α₁ + α₂ - 1⌉)
    (hk : (k : ℝ) < α₁) (hk' : α₁ ≤ (k : ℝ) + 1) :
    (-1 : ℝ) ^ k = (-1 : ℝ) ^ m ∧ (1 ≤ k → α₂ ≤ (m : ℝ) - k) := by
  have hmlt : (m : ℝ) < α₁ + α₂ := by
    have hlt : ((⌈α₁ + α₂ - 1⌉ : ℤ) : ℝ) < (α₁ + α₂ - 1) + 1 := Int.ceil_lt_add_one _
    rw [← hm] at hlt
    push_cast at hlt
    linarith
  have hmle : α₁ + α₂ ≤ (m : ℝ) + 1 := by
    have hle : α₁ + α₂ - 1 ≤ ((⌈α₁ + α₂ - 1⌉ : ℤ) : ℝ) := Int.le_ceil _
    rw [← hm] at hle
    push_cast at hle
    linarith
  have core : ∀ a : ℝ, 0 < a → a < α₁ → (m : ℝ) - α₂ < a → ∀ j : ℕ, (j : ℝ) < a →
      a < (j : ℝ) + 1 → (-1 : ℝ) ^ j = (-1 : ℝ) ^ m := by
    intro a ha0 haα hma j hj hj'
    obtain ⟨b, hb0, hbα, hab⟩ : ∃ b : ℝ, 0 < b ∧ b < α₂ ∧ (m : ℝ) < a + b := by
      have hmaxlt : max 0 ((m : ℝ) - a) < α₂ := max_lt h₂ (by linarith)
      have hmax1 : (0 : ℝ) ≤ max 0 ((m : ℝ) - a) := le_max_left _ _
      have hmax2 : (m : ℝ) - a ≤ max 0 ((m : ℝ) - a) := le_max_right _ _
      exact ⟨(max 0 ((m : ℝ) - a) + α₂) / 2, by linarith, by linarith, by linarith⟩
    have hceil : ((⌈α₁ + α₂ - 1⌉ : ℤ) : ℝ) < a + b := by
      rw [← hm]
      push_cast
      exact hab
    have hconj := hsafe a b ha0 haα hb0 hbα hceil
    have hsa : 0 < (-1 : ℝ) ^ j * Real.sin (π * a) := sign_sin_pi_mul j hj hj'
    have hsab : 0 < (-1 : ℝ) ^ m * Real.sin (π * (a + b)) :=
      sign_sin_pi_mul m hab (by linarith)
    exact neg_one_pow_eq_of_mul_nonneg hsa hsab hconj.1
  have hpar : (-1 : ℝ) ^ k = (-1 : ℝ) ^ m := by
    have hmax1 : (k : ℝ) ≤ max (k : ℝ) ((m : ℝ) - α₂) := le_max_left _ _
    have hmax2 : (m : ℝ) - α₂ ≤ max (k : ℝ) ((m : ℝ) - α₂) := le_max_right _ _
    have hmaxlt : max (k : ℝ) ((m : ℝ) - α₂) < α₁ := max_lt hk (by linarith)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact core ((max (k : ℝ) ((m : ℝ) - α₂) + α₁) / 2) (by linarith) (by linarith)
      (by linarith) k (by linarith) (by linarith)
  refine ⟨hpar, ?_⟩
  intro hk1
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hjr : ((j : ℝ)) < ((j : ℝ)) + 1 := by linarith
  have hmax1 : (j : ℝ) ≤ max (j : ℝ) ((m : ℝ) - α₂) := le_max_left _ _
  have hmax2 : (m : ℝ) - α₂ ≤ max (j : ℝ) ((m : ℝ) - α₂) := le_max_right _ _
  have hcast : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
  have hcon' : (m : ℝ) - α₂ < (j : ℝ) + 1 := by
    rw [hcast] at hcon
    linarith
  have hmaxlt : max (j : ℝ) ((m : ℝ) - α₂) < (j : ℝ) + 1 := max_lt hjr hcon'
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hkα : (j : ℝ) + 1 < α₁ := by rw [hcast] at hk; linarith
  have h1 : (-1 : ℝ) ^ j = (-1 : ℝ) ^ m :=
    core ((max (j : ℝ) ((m : ℝ) - α₂) + ((j : ℝ) + 1)) / 2) (by linarith) (by linarith)
      (by linarith) j (by linarith) (by linarith)
  have hx : (-1 : ℝ) ^ j = (-1 : ℝ) ^ (j + 1) := h1.trans hpar.symm
  rw [pow_succ] at hx
  have hzero : ((-1 : ℝ)) ^ j = 0 := by linarith
  exact pow_ne_zero j (by norm_num : (-1 : ℝ) ≠ 0) hzero

/-! ## The classification -/

/-- **Classification of the pairs of positive orders that the power-law test does not
obstruct.**  Exactly the region `α₁ + α₂ ≤ 1` together with the corner triangles attached to
the even lattice survives. -/
theorem powerLawSafe_iff {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    PowerLawSafe α₁ α₂ ↔ α₁ + α₂ ≤ 1 ∨
      ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 2 * (m₁ : ℝ) - 1 < α₁ ∧ α₁ ≤ 2 * (m₁ : ℝ) ∧
        2 * (m₂ : ℝ) - 1 < α₂ ∧ α₂ ≤ 2 * (m₂ : ℝ) ∧
        (2 * (m₁ : ℝ) - α₁) + (2 * (m₂ : ℝ) - α₂) < 1 := by
  constructor
  · intro hsafe
    by_cases hN : α₁ + α₂ ≤ 1
    · exact Or.inl hN
    rw [not_le] at hN
    right
    have hceilpos : 0 < ⌈α₁ + α₂ - 1⌉ := Int.ceil_pos.2 (by linarith)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = ⌈α₁ + α₂ - 1⌉ :=
      ⟨(⌈α₁ + α₂ - 1⌉).toNat, Int.toNat_of_nonneg hceilpos.le⟩
    have hm1 : 1 ≤ m := by
      have : (0 : ℤ) < (m : ℤ) := by rw [hm]; exact hceilpos
      exact_mod_cast this
    obtain ⟨k₁, hk₁, hk₁'⟩ := exists_unitInterval_index h₁
    obtain ⟨k₂, hk₂, hk₂'⟩ := exists_unitInterval_index h₂
    obtain ⟨hpar₁, hle₁⟩ := neg_one_pow_eq_and_le_of_powerLawSafe h₂ hsafe hm hk₁ hk₁'
    obtain ⟨hpar₂, hle₂⟩ := neg_one_pow_eq_and_le_of_powerLawSafe h₁
      (powerLawSafe_comm hsafe) (by rw [hm, add_comm α₂ α₁]) hk₂ hk₂'
    have hmlt : (m : ℝ) < α₁ + α₂ := by
      have hlt : ((⌈α₁ + α₂ - 1⌉ : ℤ) : ℝ) < (α₁ + α₂ - 1) + 1 := Int.ceil_lt_add_one _
      rw [← hm] at hlt
      push_cast at hlt
      linarith
    have hsum : m ≤ k₁ + k₂ + 1 := by
      have hle : (⌈α₁ + α₂ - 1⌉ : ℤ) ≤ ((k₁ + k₂ + 1 : ℕ) : ℤ) := by
        refine Int.ceil_le.2 ?_
        push_cast
        linarith
      rw [← hm] at hle
      exact_mod_cast hle
    rcases Nat.even_or_odd m with hme | hmo
    · exfalso
      have hk₁e : Even k₁ := by
        by_contra h
        rw [Nat.not_even_iff_odd] at h
        rw [h.neg_one_pow, hme.neg_one_pow] at hpar₁
        norm_num at hpar₁
      have hk₂e : Even k₂ := by
        by_contra h
        rw [Nat.not_even_iff_odd] at h
        rw [h.neg_one_pow, hme.neg_one_pow] at hpar₂
        norm_num at hpar₂
      have hmk : m ≤ k₁ + k₂ := by
        rcases Nat.lt_or_ge (k₁ + k₂) m with h | h
        · exfalso
          obtain ⟨r, hr⟩ := hme
          obtain ⟨s, hs⟩ := hk₁e
          obtain ⟨t, ht⟩ := hk₂e
          omega
        · exact h
      have hmkR : (m : ℝ) ≤ (k₁ : ℝ) + (k₂ : ℝ) := by exact_mod_cast hmk
      rcases Nat.eq_zero_or_pos k₁ with hz₁ | hp₁
      · rcases Nat.eq_zero_or_pos k₂ with hz₂ | hp₂
        · omega
        · have e2 := hle₂ hp₂
          have hz : ((k₁ : ℝ)) = 0 := by rw [hz₁]; norm_num
          rw [hz] at hmkR
          linarith
      · rcases Nat.eq_zero_or_pos k₂ with hz₂ | hp₂
        · have e1 := hle₁ hp₁
          have hz : ((k₂ : ℝ)) = 0 := by rw [hz₂]; norm_num
          rw [hz] at hmkR
          linarith
        · have e1 := hle₁ hp₁
          have e2 := hle₂ hp₂
          linarith
    · have hk₁o : Odd k₁ := by
        by_contra h
        rw [Nat.not_odd_iff_even] at h
        rw [h.neg_one_pow, hmo.neg_one_pow] at hpar₁
        norm_num at hpar₁
      have hk₂o : Odd k₂ := by
        by_contra h
        rw [Nat.not_odd_iff_even] at h
        rw [h.neg_one_pow, hmo.neg_one_pow] at hpar₂
        norm_num at hpar₂
      obtain ⟨p, hp⟩ := hk₁o
      obtain ⟨q, hq⟩ := hk₂o
      have hp₁ : 1 ≤ k₁ := by omega
      have hp₂ : 1 ≤ k₂ := by omega
      have e1 := hle₁ hp₁
      have e2 := hle₂ hp₂
      have hlt : k₁ + k₂ < m := by
        by_contra h
        rw [not_lt] at h
        have hR : ((m : ℝ)) ≤ (k₁ : ℝ) + (k₂ : ℝ) := by exact_mod_cast h
        linarith
      have hmeq : m = k₁ + k₂ + 1 := by omega
      have hmR : ((m : ℝ)) = (k₁ : ℝ) + (k₂ : ℝ) + 1 := by
        rw [hmeq]; push_cast; ring
      have hk₁R : ((k₁ : ℝ)) = 2 * (p : ℝ) + 1 := by rw [hp]; push_cast; ring
      have hk₂R : ((k₂ : ℝ)) = 2 * (q : ℝ) + 1 := by rw [hq]; push_cast; ring
      refine ⟨p + 1, q + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · push_cast
        rw [hk₁R] at hk₁
        linarith
      · push_cast
        rw [hk₁R] at hk₁'
        linarith
      · push_cast
        rw [hk₂R] at hk₂
        linarith
      · push_cast
        rw [hk₂R] at hk₂'
        linarith
      · push_cast
        rw [hk₁R, hk₂R] at hmR
        linarith
  · rintro (hN | ⟨m₁, m₂, hm₁, hm₂, hA, hB, hC, hD, hE⟩)
    · intro a b ha0 haα hb0 hbα _
      have hsa : 0 < Real.sin (π * a) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have hsb : 0 < Real.sin (π * b) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have hsab : 0 < Real.sin (π * (a + b)) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      exact ⟨(mul_pos hsa hsab).le, (mul_pos hsb hsab).le⟩
    · intro a b ha0 haα hb0 hbα hceil
      obtain ⟨p, rfl⟩ : ∃ p, m₁ = p + 1 := ⟨m₁ - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q, m₂ = q + 1 := ⟨m₂ - 1, by omega⟩
      have hA' : 2 * (p : ℝ) + 1 < α₁ := by push_cast at hA; linarith
      have hB' : α₁ ≤ 2 * (p : ℝ) + 2 := by push_cast at hB; linarith
      have hC' : 2 * (q : ℝ) + 1 < α₂ := by push_cast at hC; linarith
      have hD' : α₂ ≤ 2 * (q : ℝ) + 2 := by push_cast at hD; linarith
      have hE' : (2 * (p : ℝ) + 2 - α₁) + (2 * (q : ℝ) + 2 - α₂) < 1 := by
        push_cast at hE; linarith
      have hceilval : ⌈α₁ + α₂ - 1⌉ = ((2 * (p + q + 1) + 1 : ℕ) : ℤ) := by
        refine Int.ceil_eq_iff.2 ⟨?_, ?_⟩
        · push_cast
          linarith
        · push_cast
          linarith
      rw [hceilval] at hceil
      push_cast at hceil
      have hablt : a + b < 2 * (p : ℝ) + 2 * (q : ℝ) + 4 := by linarith
      have hsab : Real.sin (π * (a + b)) < 0 := by
        refine sin_pi_mul_neg_of_odd_window (j := p + q + 1) ?_ ?_
        · push_cast
          linarith
        · push_cast
          linarith
      have hsa : Real.sin (π * a) < 0 := by
        refine sin_pi_mul_neg_of_odd_window (j := p) ?_ ?_
        · linarith
        · linarith
      have hsb : Real.sin (π * b) < 0 := by
        refine sin_pi_mul_neg_of_odd_window (j := q) ?_ ?_
        · linarith
        · linarith
      exact ⟨(mul_pos_of_neg_of_neg hsa hsab).le, (mul_pos_of_neg_of_neg hsb hsab).le⟩

end CauchyStieltjesUniversalPairs.SignClassification
