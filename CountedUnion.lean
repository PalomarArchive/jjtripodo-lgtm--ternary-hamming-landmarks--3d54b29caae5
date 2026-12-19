module
public import MatchingMultiplicity
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.OccupancyProbability
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem relation_double_count {X W : Type*} [Fintype X] [Fintype W] (R : X → W → Prop) :
    (∑ x, Fintype.card {w // R x w})=∑ w, Fintype.card {x // R x w} := by
  simp only [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Finset.sum_comm

/-- Count a union while retaining the proved minimum witness multiplicity C. -/
theorem multiplicity_union_bound {X W : Type*} [Fintype X] [Fintype W]
    (bad : X → Prop) (R : X → W → Prop) (C : ℕ) (p : ℝ)
    (hC : 0<C) (hX : 0<Fintype.card X)
    (hlower : ∀ x, bad x → C≤Fintype.card {w // R x w})
    (hprob : ∀ w, (Fintype.card {x // R x w}:ℝ)/Fintype.card X≤p) :
    (Fintype.card {x // bad x}:ℝ)/Fintype.card X≤(Fintype.card W:ℝ)/C*p := by
  have hlow : Fintype.card {x // bad x}*C≤∑ x, Fintype.card {w // R x w} := by
    rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : bad x
    · simpa [hx] using hlower x hx
    · simp [hx]
  rw [relation_double_count R] at hlow
  have hCr : (0:ℝ)<C := by exact_mod_cast hC
  have hXr : (0:ℝ)<Fintype.card X := by exact_mod_cast hX
  have hl : (Fintype.card {x // bad x}:ℝ)*C≤∑ w, (Fintype.card {x // R x w}:ℝ) := by exact_mod_cast hlow
  have hu : (∑ w, (Fintype.card {x // R x w}:ℝ))≤(Fintype.card W:ℝ)*(p*Fintype.card X) := by
    have hs := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => (div_le_iff₀ hXr).mp (hprob w))
    simpa using hs
  apply (div_le_iff₀ hXr).mpr
  calc
    (Fintype.card {x // bad x}:ℝ)≤(∑ w, (Fintype.card {x // R x w}:ℝ))/C := (le_div_iff₀ hCr).mpr hl
    _ ≤ ((Fintype.card W:ℝ)*(p*Fintype.card X))/C := div_le_div_of_nonneg_right hu hCr.le
    _ = (Fintype.card W:ℝ)/C*p*Fintype.card X := by ring

end Campaign.OccupancyProbability
