/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchyStieltjesUniversalPairs.BoundaryLineOne
import CauchyStieltjesUniversalPairs.CornerWitnessConstruction

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Complete unconditional characterisation of the universal exponent pairs

Let `M⁺_α(ℝ) = {μ ≥ 0 : ∫ (1+|τ|)^{-α} dμ(τ) < ∞}` (`MemM`) and let

```
C_α[μ](z) = ∫_ℝ (z - τ)^{-α} dμ(τ),       z ∈ ℂ ∖ ℝ,
```

be the generalised Cauchy–Stieltjes transform of order `α` (`cauchyStieltjes`), the power taken
with the principal branch, which is unambiguous because `z - τ` never meets the cut.  A pair of
positive orders `(α₁, α₂)` is **universal** (`Universal`, defined in `PowerLawExclusion`) when

```
∀ μ₁ ∈ M⁺_{α₁}(ℝ), ∀ μ₂ ∈ M⁺_{α₂}(ℝ), ∃ ν ∈ M⁺_{α₁+α₂}(ℝ),
    C_{α₁}[μ₁] · C_{α₂}[μ₂] = C_{α₁+α₂}[ν]  on ℂ ∖ ℝ.
```

The universal quantifiers over the full measure classes `M⁺_{α₁}(ℝ)` and `M⁺_{α₂}(ℝ)` — with no
finiteness, support or absolute-continuity restriction — carry the entire content of the problem,
because for restricted classes (two finite measures, two measures supported in a common half line,
or one compactly supported measure) positivity holds at *all* pairs of positive orders.

## The master equivalence (unconditional)

```
Universal α₁ α₂  ↔  α₁ + α₂ < 1  ∨  (∃ m₁ m₂ ≥ 1, α₁ = 2m₁ ∧ α₂ = 2m₂)
```

for all `α₁, α₂ > 0` (`universal_pairs_iff`, `universal_pairs_eq`), proved here with **zero**
unproved hypotheses:

* `universal_of_sum_lt_one` — below the critical line, via the Euler probability kernel and the
  sector cone bound (`PositivityBelowOne.exists_memM_cauchyStieltjes_mul_eq_of_sum_lt_one`).
* `universal_of_even_even` — on the even lattice, via the hybrid interior/exterior Euler kernel
  (`EvenLatticePositivity.exists_memM_cauchyStieltjes_mul_eq_of_even_even`).
* `sum_le_one_or_even_corner_of_universal` — exclusion of `α₁ + α₂ > 1` outside the corner
  triangles via homogeneous power-law trial measures and unconditional real-order
  Stieltjes–Perron uniqueness modulo polynomials (`PowerLawExclusion`, `FractionalReduction`).
* `BoundaryLineOne.not_universal_of_sum_eq_one` — exclusion of the critical line `α₁ + α₂ = 1` via
  the logarithmic mass-divergence obstruction on the positive imaginary axis.
* `not_universal_corner_triangle` — unconditional elimination of every corner triangle off the even
  lattice by combining `CornerWitnessConstruction.cornerWitness_of_corner` with
  `CornerTriangleElimination.not_universal_of_cornerWitness` and `Universal.swap`.
-/

namespace CauchyStieltjesUniversalPairs.UniversalPairs

open Real MeasureTheory Set Filter Topology

open CauchyStieltjesUniversalPairs.SignClassification

open CauchyStieltjesUniversalPairs.PositivityBelowOne

open CauchyStieltjesUniversalPairs.EvenLatticePositivity

open CauchyStieltjesUniversalPairs.PowerLawExclusion

open CauchyStieltjesUniversalPairs.CornerTriangleElimination

open CauchyStieltjesUniversalPairs.BoundaryLineOne

open CauchyStieltjesUniversalPairs.CornerWitnessConstruction

/-! ## The two positive halves -/

/-- **Below the critical line every pair is universal.**  For `α₁, α₂ > 0` with `α₁ + α₂ < 1` and
for *every* `μ₁ ∈ M⁺_{α₁}(ℝ)`, `μ₂ ∈ M⁺_{α₂}(ℝ)` the product of the two transforms is the
transform of order `α₁ + α₂` of a positive measure of the class `M⁺_{α₁+α₂}(ℝ)`. -/
theorem universal_of_sum_lt_one {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hN : α₁ + α₂ < 1) :
    Universal α₁ α₂ := by
  intro μ₁ μ₂ hm₁ hm₂
  obtain ⟨ν, hν, hz⟩ :=
    exists_memM_cauchyStieltjes_mul_eq_of_sum_lt_one h₁ h₂ hN μ₁ μ₂ hm₁ hm₂
  exact ⟨ν, hν, fun z hzim => (hz z hzim).2⟩

/-- **Every pair of positive even integers is universal.**  For `m₁, m₂ ≥ 1` and for *every*
`μ₁ ∈ M⁺_{2m₁}(ℝ)`, `μ₂ ∈ M⁺_{2m₂}(ℝ)` the product of the two transforms is the transform of
order `2m₁ + 2m₂` of a positive measure of the class `M⁺_{2m₁+2m₂}(ℝ)`. -/
theorem universal_of_even_even {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    Universal (2 * (m₁ : ℝ)) (2 * (m₂ : ℝ)) := by
  have e1 : ((2 * m₁ : ℕ) : ℝ) = 2 * (m₁ : ℝ) := by push_cast; ring
  have e2 : ((2 * m₂ : ℕ) : ℝ) = 2 * (m₂ : ℝ) := by push_cast; ring
  have e3 : ((2 * m₁ + 2 * m₂ : ℕ) : ℝ) = 2 * (m₁ : ℝ) + 2 * (m₂ : ℝ) := by push_cast; ring
  have h := exists_memM_cauchyStieltjes_mul_eq_of_even_even hm₁ hm₂
  rw [e1, e2, e3] at h
  intro μ₁ μ₂ hp₁ hp₂
  obtain ⟨ν, hν, hz⟩ := h μ₁ μ₂ hp₁ hp₂
  exact ⟨ν, hν, fun z hzim => (hz z hzim).2⟩

/-! ## The negative half -/

/-- **Power-law restriction of universal pairs.**  A universal pair of positive orders either
satisfies `α₁ + α₂ ≤ 1` or lies in one of the corner triangles attached to the even lattice. -/
theorem sum_le_one_or_even_corner_of_universal {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hU : Universal α₁ α₂) :
    α₁ + α₂ ≤ 1 ∨ ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 2 * (m₁ : ℝ) - 1 < α₁ ∧ α₁ ≤ 2 * (m₁ : ℝ) ∧
      2 * (m₂ : ℝ) - 1 < α₂ ∧ α₂ ≤ 2 * (m₂ : ℝ) ∧
      (2 * (m₁ : ℝ) - α₁) + (2 * (m₂ : ℝ) - α₂) < 1 :=
  sum_le_one_or_corner_of_universal h₁ h₂ hU

/-- **Unconditional elimination of every corner triangle off the even lattice.** -/
theorem not_universal_corner_triangle {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hpos : 0 < δ₁ + δ₂) (hδ : δ₁ + δ₂ < 1) :
    ¬ Universal (2 * (m₁ : ℝ) - δ₁) (2 * (m₂ : ℝ) - δ₂) := by
  intro hU
  rcases lt_or_eq_of_le hδ₁ with h1 | h1
  · exact not_universal_of_cornerWitness
      (cornerWitness_of_corner hm₁ hm₂ h1 hδ₂ hδ) hU
  · have h2 : 0 < δ₂ := by linarith
    exact not_universal_of_cornerWitness
      (cornerWitness_of_corner hm₂ hm₁ h2 hδ₁ (by linarith)) hU.swap

/-! ## The unconditional master equivalence -/

/-- **Complete unconditional characterisation of the universal exponent pairs on `(0, ∞)²`.**

For all `α₁, α₂ > 0`,

```
Universal α₁ α₂  ↔  α₁ + α₂ < 1  ∨  (∃ m₁ m₂ ≥ 1, α₁ = 2 m₁ ∧ α₂ = 2 m₂).
```
-/
theorem universal_pairs_iff {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    Universal α₁ α₂ ↔ α₁ + α₂ < 1 ∨
      ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ α₁ = 2 * (m₁ : ℝ) ∧ α₂ = 2 * (m₂ : ℝ) := by
  constructor
  · intro hU
    rcases sum_le_one_or_even_corner_of_universal h₁ h₂ hU with hle | hcor
    · rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact absurd hU (not_universal_of_sum_eq_one h₁ h₂ heq)
    · obtain ⟨m₁, m₂, hm₁, hm₂, hA1, hA2, hB1, hB2, hδ⟩ := hcor
      by_cases hd₁ : α₁ = 2 * (m₁ : ℝ)
      · by_cases hd₂ : α₂ = 2 * (m₂ : ℝ)
        · exact Or.inr ⟨m₁, m₂, hm₁, hm₂, hd₁, hd₂⟩
        · exfalso
          have hδ₁ : (0 : ℝ) ≤ 2 * (m₁ : ℝ) - α₁ := by linarith
          have hδ₂ : 0 < 2 * (m₂ : ℝ) - α₂ := sub_pos.2 (lt_of_le_of_ne hB2 hd₂)
          have hnu := not_universal_corner_triangle hm₁ hm₂ hδ₁ hδ₂.le (by linarith) hδ
          rw [show 2 * (m₁ : ℝ) - (2 * (m₁ : ℝ) - α₁) = α₁ from by ring,
            show 2 * (m₂ : ℝ) - (2 * (m₂ : ℝ) - α₂) = α₂ from by ring] at hnu
          exact hnu hU
      · exfalso
        have hδ₁ : 0 < 2 * (m₁ : ℝ) - α₁ := sub_pos.2 (lt_of_le_of_ne hA2 hd₁)
        have hδ₂ : (0 : ℝ) ≤ 2 * (m₂ : ℝ) - α₂ := by linarith
        have hnu := not_universal_corner_triangle hm₁ hm₂ hδ₁.le hδ₂ (by linarith) hδ
        rw [show 2 * (m₁ : ℝ) - (2 * (m₁ : ℝ) - α₁) = α₁ from by ring,
          show 2 * (m₂ : ℝ) - (2 * (m₂ : ℝ) - α₂) = α₂ from by ring] at hnu
        exact hnu hU
  · rintro (hlt | ⟨m₁, m₂, hm₁, hm₂, rfl, rfl⟩)
    · exact universal_of_sum_lt_one h₁ h₂ hlt
    · exact universal_of_even_even hm₁ hm₂

/-- **Explicit set form of the universal exponent pairs on `(0, ∞)²`.**

The universal set is the open triangle below the critical line together with the positive even
integer lattice `(2ℕ₊)²`, and nothing else. -/
theorem universal_pairs_eq :
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ Universal p.1 p.2}
      = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
        ∪ {p : ℝ × ℝ | ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
            p.1 = 2 * (m₁ : ℝ) ∧ p.2 = 2 * (m₂ : ℝ)} := by
  ext p
  constructor
  · rintro ⟨hp₁, hp₂, hU⟩
    rcases (universal_pairs_iff hp₁ hp₂).mp hU with hlt | hev
    · exact Or.inl ⟨hp₁, hp₂, hlt⟩
    · exact Or.inr hev
  · rintro (⟨hp₁, hp₂, hlt⟩ | ⟨m₁, m₂, hm₁, hm₂, he₁, he₂⟩)
    · exact ⟨hp₁, hp₂, universal_of_sum_lt_one hp₁ hp₂ hlt⟩
    · have hp₁ : 0 < p.1 := by
        rw [he₁]
        have : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
        linarith
      have hp₂ : 0 < p.2 := by
        rw [he₂]
        have : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
        linarith
      refine ⟨hp₁, hp₂, ?_⟩
      rw [he₁, he₂]
      exact universal_of_even_even hm₁ hm₂

end CauchyStieltjesUniversalPairs.UniversalPairs
