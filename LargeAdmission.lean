module
public import SaturationJoin
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

set_option synthInstance.maxSize 512
set_option maxRecDepth 2000
namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration
attribute [local irreducible] blocks analyticC

lemma large_dimension_saturating_set {d : ℕ} (hd : 3^blocks≤d) :
    ∃S : Finset (Fin d → F3),S.Nonempty ∧ S.card≤(9*blocks)*d ∧ Saturates S := by
  obtain ⟨W,he,hc⟩ := exists_good_family_large_dimension hd
  obtain ⟨h50,_,_⟩ := large_dimension_bounds hd
  have hd1 : 1<d := lt_of_lt_of_le (by decide : 1<50) h50
  obtain ⟨_,hsmall,hm⟩ := dimension_minimal hd1
  refine ⟨familySet W,familySet_nonempty W,?_,familySet_saturates W hm hsmall he hc⟩
  rw [familySet_card W hsmall hc]
  calc
    _≤(3*blocks)*(3*d) := Nat.mul_le_mul_left _ (Nat.le_of_lt hsmall)
    _=(9*blocks)*d := by ring

end Campaign.GlobalHamming
