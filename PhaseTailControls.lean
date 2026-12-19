module
public import ConditionalPhaseTail
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.PhaseTail
open Campaign.GaussianBudget Campaign.FiniteConcentration Campaign.TernaryAtom

theorem exact_large_tail_constant : (2:ℝ)*80400*16^2=41164800 := by norm_num

theorem small_range_constant_slack : (400:ℝ)*800<41164800 := by norm_num

theorem one_step_atom_above_phase_cutoff : (5/16:ℝ)<atomMass 1 0 := by
  rw [one_step_center_third]
  norm_num

theorem gaussian_boundary_400 :
    (1/Real.sqrt (400:ℝ))*(1+Real.sqrt (Real.pi/(100/400)))≤1/4 :=
  gaussian_expectation_factor 400 (by norm_num)

theorem strict_bad_event_boundary : (if (5/16:ℝ)<5/16 then (1:ℝ) else 0)=0 := by norm_num

end Campaign.PhaseTail
