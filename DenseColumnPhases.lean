module
public import HierarchySampling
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
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration Campaign.FullTable Campaign.PhaseTail Campaign.TernaryAtom

def densePhaseEquiv (L : Type*) : (L → F3) ≃ ((Vec 0 × L) → F3) where
  toFun c x := c x.2
  invFun w j := w (0,j)
  left_inv c := rfl
  right_inv w := by
    funext x
    exact congrArg w (Prod.ext (Subsingleton.elim (0 : Vec 0) x.1) rfl)

theorem dense_statistic_eq {m : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (g : Phases (0+m)) (columns : L → Vec (0+m)) (offset : L → F3) (negative : L → Bool) (c : L → F3) :
    blockTie g columns (fun j => offset j+c j) negative=
      actualTie (l:=0) (n:=m) g columns (fun _ j => offset j) (fun _ j => negative j) (fun _ => 0) (densePhaseEquiv L c) := by
  unfold blockTie actualTie signedSum rowOffset densePhaseEquiv
  apply mean_congr
  intro r
  congr 1
  simp only [zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  change r.2+(offset j+c j)+kernel g r.1 (columns j)=r.2+offset j+kernel g r.1 (columns j)+c j
  ring

/-- Dense branch uses the actual independent COLUMN shifts, not an imaginary level0. -/
theorem dense_column_phase_tail_aux {m : ℕ} {L : Type*} [Fintype L] [Nonempty L] [DecidableEq L]
    (hr : 3≤Fintype.card L) (g : Phases (0+m)) (columns : L → Vec (0+m)) (hinj : Function.Injective columns)
    (offset : L → F3) (negative : L → Bool) :
    mean (fun c : L → F3 => if (5/16:ℝ)<blockTie g columns (fun j => offset j+c j) negative then 1 else 0)≤
      Real.exp (-(Fintype.card L:ℝ)/41164800) := by
  simp_rw [dense_statistic_eq]
  rw [mean_equiv (densePhaseEquiv L) (fun w : (Vec 0 × L) → F3 =>
    if (5/16:ℝ)<actualTie (l:=0) (n:=m) g columns (fun _ j => offset j) (fun _ j => negative j) (fun _ => 0) w then 1 else 0)]
  have hi : Function.Injective (fun j => tail (l:=0) (columns j)) := by
    intro i j he
    apply hinj
    funext k
    refine Fin.addCases (fun i => Fin.elim0 i) (fun i => congrFun he i) k
  have ht := actual_conditional_phase_tail (l:=0) (n:=m) hr g columns hi
    (fun _ j => offset j) (fun _ j => negative j) (fun _ => 0)
  simpa [badTieMass] using ht

/-- Same actual-column law at an arbitrary dimension, with no level0 hierarchy table. -/
theorem dense_column_phase_tail {m : ℕ} {L : Type*} [Fintype L] [Nonempty L] [DecidableEq L]
    (hr : 3≤Fintype.card L) (g : Phases m) (columns : L → Vec m) (hinj : Function.Injective columns)
    (offset : L → F3) (negative : L → Bool) :
    mean (fun c : L → F3 => if (5/16:ℝ)<blockTie g columns (fun j => offset j+c j) negative then 1 else 0)≤
      Real.exp (-(Fintype.card L:ℝ)/41164800) := by
  have ht := dense_column_phase_tail_aux (m:=m) (L:=L) hr
  rw [Nat.zero_add] at ht
  exact ht g columns hinj offset negative

end Campaign.GlobalHamming
