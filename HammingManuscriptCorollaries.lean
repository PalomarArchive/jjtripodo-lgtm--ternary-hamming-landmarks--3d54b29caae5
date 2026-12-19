module
public import GlobalControls
public import HammingManuscriptLower
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace TernaryLower

/-- The form of the lower bound used in the main displayed theorem. -/
theorem logarithmic_excess_dimension {d : ℕ} (hd : 2 ≤ d) (S : Finset (TernaryWord d))
    (hn : S.Nonempty) (hs : Saturated S) :
    (2*d+1 : ℕ) + (3/5 : ℝ) * (Real.log (2*d+1 : ℕ) / Real.log 2) ≤ (S.card : ℝ) := by
  have h := logarithmic_excess_real hd S hn hs
  have hr := rao S hn hs
  have hp : 0 < ((2*d+1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*d+1 by omega)
  have hr' : ((2*d+1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hr
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev := div_le_div_of_nonneg_right (Real.log_le_log hp hr') hl.le
  linarith

/-- The ordinary landmark number in dimension one is exactly three,
expressed without a separate minimization API. -/
theorem one_dimension_exact :
    (∃ S : Finset (TernaryWord 1), S.Nonempty ∧ Saturated S ∧ S.card = 3) ∧
    ∀ S : Finset (TernaryWord 1), S.Nonempty → Saturated S → 3 ≤ S.card := by
  constructor
  · exact ⟨Finset.univ,Finset.univ_nonempty,
      Campaign.GlobalHamming.dimension_one_full_cube_saturates,
      Campaign.GlobalHamming.dimension_one_full_cube_card⟩
  · exact fun S hn hs => rao S hn hs

end TernaryLower
#print axioms TernaryLower.logarithmic_excess_dimension
#print axioms TernaryLower.one_dimension_exact
