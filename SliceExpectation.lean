module
public import IntegerGaussianExpectation
public import IndexedProduct
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.PhaseTail
open scoped BigOperators
open Campaign.GaussianBudget Campaign.FiniteConcentration Campaign.TernaryAtom Campaign.TriangularHamming

noncomputable def orientation (negative : Bool) : ℝ := if negative then -1 else 1

theorem orientation_sq (negative : Bool) : orientation negative^2=1 := by cases negative <;> norm_num [orientation]

def signedSum {J : Type*} [Fintype J] [DecidableEq J] (negative : J → Bool) (offset : J → F3) (w : J → F3) : ℤ :=
  ∑ j, (if negative j then (-1:ℤ) else 1)*intStep (offset j+w j)

theorem signedSum_real {J : Type*} [Fintype J] [DecidableEq J] (negative : J → Bool) (offset : J → F3) (w : J → F3) :
    (signedSum negative offset w : ℝ)=∑ j, orientation (negative j)*increment (offset j+w j) := by
  simp [signedSum,orientation,intStep_real]

theorem signedSum_reindex {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (negative : J → Bool) (offset : J → F3) (w : I → F3) :
    signedSum negative offset (reindexCube e w)=signedSum (fun i => negative (e i)) (fun i => offset (e i)) w := by
  unfold signedSum
  rw [← Equiv.sum_comp e (fun j => (if negative j then (-1:ℤ) else 1)*intStep (offset j+(reindexCube e w) j))]
  simp [reindexCube]

theorem indexed_gaussian_expectation {J : Type*} [Fintype J] [DecidableEq J] (hJ : 400≤Fintype.card J)
    (negative : J → Bool) (offset : J → F3) (T : ℤ) :
    mean (fun w : J → F3 => gaussian (100/Fintype.card J) ((T+signedSum negative offset w : ℤ):ℝ))≤1/4 := by
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  rw [← mean_equiv (reindexCube e)]
  simp_rw [signedSum_reindex]
  exact large_ternary_gaussian_expectation (Fintype.card J) hJ (fun i => negative (e i)) (fun i => offset (e i)) T

def curryCube {I J A : Type*} : ((I × J) → A) ≃ (I → J → A) where
  toFun w i j := w (i,j)
  invFun w c := w c.1 c.2
  left_inv w := by funext c; rfl
  right_inv w := by funext i j; rfl

theorem mean_slice {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]
    (i : I) (f : (J → A) → ℝ) :
    mean (fun w : (I × J) → A => f (fun j => w (i,j)))=mean f := by
  have he := mean_equiv (curryCube : ((I × J) → A) ≃ (I → J → A)) (fun w => f (w i))
  exact he.trans (mean_eval i f)

def rowOffset {l n : ℕ} {J : Type*} (g : Phases (l+n)) (columns : J → Vec (l+n))
    (offset : Vec l → J → F3) (r : RowIndex (l+n)) (j : J) : F3 :=
  r.2+offset (head r.1) j+kernel g r.1 (columns j)

theorem actual_row_signed {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n)) (offset : Vec l → J → F3)
    (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ)
    (w : (Vec l × J) → F3) (r : RowIndex (l+n)) :
    rowValue (actualD g columns offset (fun a j => orientation (negative a j))) (fun r => (T r:ℝ)) phaseVector w r =
      ((T r+signedSum (negative (head r.1)) (rowOffset g columns offset r) (fun j => w (head r.1,j)) : ℤ):ℝ) := by
  rw [actual_rowValue]
  push_cast
  rw [signedSum_real]
  rfl

/-- Genuine expectation bound on the ACTUAL original-row Gaussian statistic. -/
theorem actual_gaussian_mean_le_quarter {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (hJ : 400≤Fintype.card J) (g : Phases (l+n)) (columns : J → Vec (l+n))
    (offset : Vec l → J → F3) (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) :
    mean (actualGaussian g columns offset (fun a j => orientation (negative a j)) (fun r => (T r:ℝ)))≤1/4 := by
  unfold actualGaussian phaseStatistic gaussianMean
  rw [mean_comm]
  have hp (r : RowIndex (l+n)) :
      mean (fun w : (Vec l × J) → F3 => gaussian (100/Fintype.card J)
        (rowValue (actualD g columns offset (fun a j => orientation (negative a j))) (fun r => (T r:ℝ)) phaseVector w r))≤1/4 := by
    simp_rw [actual_row_signed]
    rw [mean_slice (head r.1) (fun z : J → F3 => gaussian (100/Fintype.card J) ((T r+signedSum (negative (head r.1)) (rowOffset g columns offset r) z : ℤ):ℝ))]
    exact indexed_gaussian_expectation hJ (negative (head r.1)) (rowOffset g columns offset r) (T r)
  have h := mean_mono _ (fun _ : RowIndex (l+n) => (1/4:ℝ)) hp
  simpa using h

end Campaign.PhaseTail
