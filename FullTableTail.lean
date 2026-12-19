module
public import ActualSingletons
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

noncomputable def restResidual {l n : ℕ} {L : Type*} [Fintype L]
    (hn : 0<n) (g : Phases (l+n)) (H : LevelTable l n hn) (columns : L → Vec (l+n))
    (offset : Vec l → L → F3) (negative : Vec l → L → Bool) (r : RowIndex (l+n)) : ℤ :=
  ∑ i : Others columns, fullTerm hn g H columns offset negative r i.1

noncomputable def fullTie {l n : ℕ} {L : Type*} [Fintype L]
    (hn : 0<n) (g : Phases (l+n)) (H : LevelTable l n hn) (columns : L → Vec (l+n))
    (offset : Vec l → L → F3) (negative : Vec l → L → Bool) : ℝ :=
  mean (fun r : RowIndex (l+n) => if (∑ j : L, fullTerm hn g H columns offset negative r j)=0 then 1 else 0)

/-- Split the FULL original-label integer sum. The residual is derived from the
actual nonsingleton terms and proved unchanged, not supplied as an independent oracle. -/
theorem full_sum_overwrite {l n : ℕ} {L : Type*} [Fintype L]
    (hl : 0<l) (hn : 0<n) (g : Phases (l+n)) (H : LevelTable l n hn)
    (columns : L → Vec (l+n)) (offset : Vec l → L → F3) (negative : Vec l → L → Bool)
    (w : (Vec l × Singletons columns) → F3) (r : RowIndex (l+n)) :
    (∑ j : L, fullTerm hn g (extendPhases hn (fun j : Singletons columns => columns j.1) H w) columns offset negative r j)=
      restResidual hn g H columns offset negative r+
      signedSum (fun j : Singletons columns => negative (head r.1) j.1)
        (rowOffset (replaceLevel g (splitCut l n hn) (fun _ _ => 0))
          (fun j : Singletons columns => columns j.1) (fun a j => offset a j.1) r)
        (fun j => w (head r.1,j)) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (IsSingletonSuffix columns)
    (fun j => fullTerm hn g (extendPhases hn (fun j : Singletons columns => columns j.1) H w) columns offset negative r j)]
  simp_rw [singleton_term hl hn g H columns offset negative w r,
    other_term_unchanged hl hn g H columns offset negative w r]
  unfold restResidual signedSum rowOffset
  rw [add_comm]

/-- Exact full physical tie statistic after selected overwrite. -/
theorem fullTie_overwrite {l n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (hl : 0<l) (hn : 0<n) (g : Phases (l+n)) (H : LevelTable l n hn)
    (columns : L → Vec (l+n)) (offset : Vec l → L → F3) (negative : Vec l → L → Bool)
    (w : (Vec l × Singletons columns) → F3) :
    fullTie hn g (extendPhases hn (fun j : Singletons columns => columns j.1) H w) columns offset negative=
      actualTie (replaceLevel g (splitCut l n hn) (fun _ _ => 0))
        (fun j : Singletons columns => columns j.1) (fun a j => offset a j.1)
        (fun a j => negative a j.1) (restResidual hn g H columns offset negative) w := by
  unfold fullTie actualTie
  apply mean_congr
  intro r
  rw [full_sum_overwrite hl hn g H columns offset negative w r]
  rfl

/-- COMPLETE uniform full-level-table tail on ALL original labels. The selected
singleton law is derived from the overwrite-swap equivalence; all nonsingleton
residuals are literal fixed terms under that disintegration. -/
theorem full_table_phase_tail {l n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (hl : 0<l) (hn : 0<n) (g : Phases (l+n)) (columns : L → Vec (l+n))
    (hs : 3≤Fintype.card (Singletons columns))
    (offset : Vec l → L → F3) (negative : Vec l → L → Bool) :
    mean (fun H : LevelTable l n hn => if (5/16:ℝ)<fullTie hn g H columns offset negative then 1 else 0)≤
      Real.exp (-((3:ℝ)^l*Fintype.card (Singletons columns))/41164800) := by
  haveI : Nonempty (Singletons columns) := Fintype.card_pos_iff.mp (by omega)
  rw [← full_table_disintegration hn (fun j : Singletons columns => columns j.1) (singleton_tail_injective columns)]
  have ht (H : LevelTable l n hn) :
      mean (fun w : (Vec l × Singletons columns) → F3 =>
        if (5/16:ℝ)<fullTie hn g (extendPhases hn (fun j : Singletons columns => columns j.1) H w) columns offset negative then 1 else 0)≤
        Real.exp (-((3:ℝ)^l*Fintype.card (Singletons columns))/41164800) := by
    simp_rw [fullTie_overwrite hl hn g H columns offset negative]
    exact actual_conditional_phase_tail hs (replaceLevel g (splitCut l n hn) (fun _ _ => 0))
      (fun j : Singletons columns => columns j.1) (singleton_tail_injective columns)
      (fun a j => offset a j.1) (fun a j => negative a j.1) (restResidual hn g H columns offset negative)
  have hu := mean_mono _ (fun _ : LevelTable l n hn =>
    Real.exp (-((3:ℝ)^l*Fintype.card (Singletons columns))/41164800)) ht
  simpa using hu

/-- Literal normalized count over all full hierarchy-level tables. -/
theorem full_table_count_tail {l n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (hl : 0<l) (hn : 0<n) (g : Phases (l+n)) (columns : L → Vec (l+n))
    (hs : 3≤Fintype.card (Singletons columns))
    (offset : Vec l → L → F3) (negative : Vec l → L → Bool) :
    ((Finset.univ.filter (fun H : LevelTable l n hn => (5/16:ℝ)<fullTie hn g H columns offset negative)).card:ℝ)/
      Fintype.card (LevelTable l n hn) ≤ Real.exp (-((3:ℝ)^l*Fintype.card (Singletons columns))/41164800) := by
  simpa [mean] using full_table_phase_tail hl hn g columns hs offset negative

end Campaign.FullTable
