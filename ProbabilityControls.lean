module
public import OccupancyEntropyBound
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

/-- Both orientations and pair orders are counted; h=2 gives eight witnesses. -/
theorem two_pair_multiplicity : (2:ℕ)^2*Nat.factorial 2=8 := by norm_num
theorem three_pair_multiplicity : (2:ℕ)^3*Nat.factorial 3=48 := by norm_num

/-- The actual permutation family, not an informal symmetry factor. -/
theorem actual_two_pair_reorder_card :
    Fintype.card ((Fin 2 → Equiv.Perm (Fin 2)) × Equiv.Perm (Fin 2))=8 := by
  simp [Fintype.card_perm]

/-- The proven exponential-series factorial bound has the right first endpoint. -/
theorem factorial_endpoint_one : (1:ℝ)/(Nat.factorial 1)≤(3/(1:ℝ))^1 := by norm_num

/-- An injection sample satisfying the final hypotheses is nonempty. -/
theorem final_sample_positive (M r : ℕ) (hr : 2*r≤M) : 0<M.descFactorial r := by
  apply Nat.descFactorial_pos.mpr
  omega

end Campaign.OccupancyProbability
