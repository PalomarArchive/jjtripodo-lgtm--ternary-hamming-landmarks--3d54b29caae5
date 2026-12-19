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

namespace Campaign.GlobalHamming
open Campaign.TriangularHamming Campaign.FiniteConcentration
attribute [local irreducible] blocks analyticC

/-- Exact ordinary Hamming version of the manuscript's main two-sided
theorem, with log₂ written as a ratio of natural logarithms. Both assertions
concern distinct landmarks and all distinct pairs of endpoints. -/
theorem manuscript_two_sided :
    (∃ K : ℕ, ∀ d : ℕ, 0 < d → ∃ S : Finset (Fin d → F3), S.Nonempty ∧
      S.card ≤ K*d ∧ TernaryLower.Saturated S) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ S : Finset (Fin d → F3), S.Nonempty →
      TernaryLower.Saturated S →
      (2*d+1 : ℕ) + (3/5 : ℝ) * (Real.log S.card / Real.log 2) ≤ (S.card : ℝ)) := by
  constructor
  · exact exists_linear_hamming_saturating_sets
  · exact fun _ hd S hn hs => TernaryLower.logarithmic_excess_real hd S hn hs

end Campaign.GlobalHamming
#print axioms Campaign.GlobalHamming.manuscript_two_sided
