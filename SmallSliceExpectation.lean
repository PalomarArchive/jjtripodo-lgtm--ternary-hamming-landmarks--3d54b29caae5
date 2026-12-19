module
public import LargePhaseTail
public import SeparatedSlices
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
open scoped BigOperators
open Campaign.GaussianBudget Campaign.FiniteConcentration Campaign.TernaryAtom Campaign.TriangularHamming

theorem finite_signed_tie_mean (n : ℕ) (hn : 3≤n)
    (negative : Fin n → Bool) (offset : Fin n → F3) (T : ℤ) :
    mean (fun w : Cube F3 n => if T+signedSum negative offset w=0 then (1:ℝ) else 0)≤7/27 := by
  have h := ternary_atom_le_seven_twentyseven n hn (-T)
  rw [← permuted_atomMass n (fun i => signedShift (negative i) (offset i)) (-T)] at h
  simp only [signedShift_step] at h
  have he (w : Cube F3 n) : (if T+signedSum negative offset w=0 then (1:ℝ) else 0)=
      if (∑ i, (if negative i then (-1:ℤ) else 1)*intStep (offset i+w i)) = -T then 1 else 0 := by
    unfold signedSum
    congr 1
    apply propext
    omega
  rw [mean_congr _ _ he]
  exact h

theorem indexed_tie_expectation {J : Type*} [Fintype J] [DecidableEq J]
    (hJ : 3≤Fintype.card J) (negative : J → Bool) (offset : J → F3) (T : ℤ) :
    mean (fun w : J → F3 => if T+signedSum negative offset w=0 then (1:ℝ) else 0)≤7/27 := by
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  rw [← mean_equiv (reindexCube e)]
  simp_rw [signedSum_reindex]
  exact finite_signed_tie_mean (Fintype.card J) hJ (fun i => negative (e i)) (fun i => offset (e i)) T

noncomputable def sliceTie {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n)) (offset : Vec l → J → F3)
    (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) (a : Vec l) (w : J → F3) : ℝ :=
  mean (fun r : RowIndex n => if T (rowAppendEquiv l n (a,r))+
    signedSum (negative a) (rowOffset g columns offset (rowAppendEquiv l n (a,r))) w=0 then 1 else 0)

theorem sliceTie_range {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n)) (offset : Vec l → J → F3)
    (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) (a : Vec l) (w : J → F3) :
    0≤sliceTie g columns offset negative T a w ∧ sliceTie g columns offset negative T a w≤1 := by
  constructor
  · apply mean_nonneg
    intro r
    split_ifs <;> norm_num
  · have h := mean_mono
      (fun r : RowIndex n => if T (rowAppendEquiv l n (a,r))+
        signedSum (negative a) (rowOffset g columns offset (rowAppendEquiv l n (a,r))) w=0 then (1:ℝ) else 0)
      (fun _ => (1:ℝ)) (fun _ => by split_ifs <;> norm_num)
    simpa [sliceTie] using h

theorem sliceTie_expectation {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (hJ : 3≤Fintype.card J) (g : Phases (l+n)) (columns : J → Vec (l+n)) (offset : Vec l → J → F3)
    (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) (a : Vec l) :
    mean (sliceTie g columns offset negative T a)≤7/27 := by
  unfold sliceTie
  rw [mean_comm]
  have h := mean_mono _ (fun _ : RowIndex n => (7/27:ℝ)) (fun r =>
    indexed_tie_expectation hJ (negative a) (rowOffset g columns offset (rowAppendEquiv l n (a,r)))
      (T (rowAppendEquiv l n (a,r))))
  simpa using h

/-- Exact full-original-row decomposition into independent prefix slices. -/
theorem actualTie_curried {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n)) (offset : Vec l → J → F3)
    (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) (w : Vec l → J → F3) :
    actualTie g columns offset negative T (curryCube.symm w)=
      sliceStatistic (sliceTie g columns offset negative T) w := by
  unfold actualTie sliceStatistic sliceTie
  rw [← mean_equiv (rowAppendEquiv l n),mean_prod]
  simp [rowAppendEquiv,curryCube]

end Campaign.PhaseTail
