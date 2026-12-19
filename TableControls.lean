module
public import FullTableTail
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.FullTable
open scoped BigOperators
open Campaign.TriangularHamming Campaign.GaussianBudget Campaign.FiniteConcentration Campaign.PhaseTail

/-- Empty selected families do not silently change any unselected table entry. -/
theorem empty_selected_preserves_table {l n : ℕ} (hn : 0<n)
    (columns : Fin 0 → Vec (l+n)) (H : LevelTable l n hn) (w : (Vec l × Fin 0) → F3) :
    extendPhases hn columns H w=H := by
  funext p s
  exact extendPhases_off hn columns H w p s (fun j => Fin.elim0 j)

/-- A genuinely suffix-injective family consists entirely of singleton labels. -/
theorem injective_suffixes_singletons {l n : ℕ} {L : Type*} (columns : L → Vec (l+n))
    (hi : Function.Injective (fun j => tail (columns j))) (j : L) : IsSingletonSuffix columns j := by
  intro i he
  exact hi he

/-- Conversely a shared suffix with a distinct original label rules out singleton status. -/
theorem collision_not_singleton {l n : ℕ} {L : Type*} (columns : L → Vec (l+n))
    (i j : L) (hij : i≠j) (hs : tail (columns i)=tail (columns j)) : ¬IsSingletonSuffix columns j := by
  intro h
  exact hij (h i hs)

end Campaign.FullTable
