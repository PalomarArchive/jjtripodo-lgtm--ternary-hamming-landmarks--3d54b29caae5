module
public import PhaseTableSwap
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
open Campaign.TriangularHamming Campaign.GaussianBudget Campaign.FiniteConcentration Campaign.PhaseTail Campaign.TernaryAtom
attribute [local instance] Classical.propDecidable

def IsSingletonSuffix {l n : ℕ} {L : Type*} (columns : L → Vec (l+n)) (j : L) : Prop :=
  ∀ i, tail (columns i)=tail (columns j) → i=j
abbrev Singletons {l n : ℕ} {L : Type*} (columns : L → Vec (l+n)) := {j : L // IsSingletonSuffix columns j}
abbrev Others {l n : ℕ} {L : Type*} (columns : L → Vec (l+n)) := {j : L // ¬IsSingletonSuffix columns j}

theorem singleton_tail_injective {l n : ℕ} {L : Type*} (columns : L → Vec (l+n)) :
    Function.Injective (fun j : Singletons columns => tail (columns j.1)) := by
  intro j k he
  exact Subtype.ext (k.2 j.1 he)

theorem suffix_eq_tail_eq {l n : ℕ} (hn : 0<n) (v w : Vec (l+n))
    (he : suffix v (splitCut l n hn)=suffix w (splitCut l n hn)) : tail v=tail w := by
  funext i
  exact congrFun he ⟨Fin.natAdd l i,by change l≤l+i.val; omega⟩

theorem singleton_suffix_ne_other {l n : ℕ} {L : Type*} (hn : 0<n) (columns : L → Vec (l+n))
    (j : Singletons columns) (i : Others columns) :
    suffix (columns j.1) (splitCut l n hn)≠suffix (columns i.1) (splitCut l n hn) := by
  intro he
  have ht := suffix_eq_tail_eq hn _ _ he
  have hij := j.2 i.1 ht.symm
  apply i.2
  simpa [hij] using j.2

/-- Literal original-column integer contribution under a full interior table. -/
def fullTerm {l n : ℕ} {L : Type*} (hn : 0<n) (g : Phases (l+n)) (H : LevelTable l n hn)
    (columns : L → Vec (l+n)) (offset : Vec l → L → F3) (negative : Vec l → L → Bool)
    (r : RowIndex (l+n)) (j : L) : ℤ :=
  (if negative (head r.1) j then -1 else 1)*intStep
    (r.2+offset (head r.1) j+kernel (replaceLevel g (splitCut l n hn) H) r.1 (columns j))

/-- Actual nonsingleton contributions are independent of the selected overwrite,
proved from singleton suffix separation rather than assumed as a residual premise. -/
theorem other_term_unchanged {l n : ℕ} {L : Type*} (hl : 0<l) (hn : 0<n)
    (g : Phases (l+n)) (H : LevelTable l n hn) (columns : L → Vec (l+n))
    (offset : Vec l → L → F3) (negative : Vec l → L → Bool)
    (w : (Vec l × Singletons columns) → F3) (r : RowIndex (l+n)) (i : Others columns) :
    fullTerm hn g (extendPhases hn (fun j : Singletons columns => columns j.1) H w) columns offset negative r i.1=
      fullTerm hn g H columns offset negative r i.1 := by
  unfold fullTerm
  rw [kernel_phase_decomposition g _ hl (extendPhases hn (fun j : Singletons columns => columns j.1) H w),kernel_phase_decomposition g _ hl H]
  rw [extendPhases_off hn _ H w _ _ (fun j => singleton_suffix_ne_other hn columns j i)]

theorem singleton_term {l n : ℕ} {L : Type*} (hl : 0<l) (hn : 0<n)
    (g : Phases (l+n)) (H : LevelTable l n hn) (columns : L → Vec (l+n))
    (offset : Vec l → L → F3) (negative : Vec l → L → Bool)
    (w : (Vec l × Singletons columns) → F3) (r : RowIndex (l+n)) (j : Singletons columns) :
    fullTerm hn g (extendPhases hn (fun j : Singletons columns => columns j.1) H w) columns offset negative r j.1=
      (if negative (head r.1) j.1 then (-1:ℤ) else 1)*intStep
        (r.2+offset (head r.1) j.1+kernel (replaceLevel g (splitCut l n hn) (fun _ _ => 0)) r.1 (columns j.1)+w (head r.1,j)) := by
  unfold fullTerm
  rw [kernel_phase_decomposition g _ hl,← cutPrefix_head hn r.1]
  rw [extendPhases_at hn _ (singleton_tail_injective columns)]
  congr 2
  ring

end Campaign.FullTable
