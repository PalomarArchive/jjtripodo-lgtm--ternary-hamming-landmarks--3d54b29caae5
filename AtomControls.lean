module
public import ShiftedAtoms
public import TernaryBasis
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.TernaryAtom
open scoped BigOperators
open Campaign.FiniteConcentration Campaign.TriangularHamming

def signedShift (negative : Bool) (c : F3) : F3 ≃ F3 where
  toFun x := if negative then -(c+x) else c+x
  invFun y := if negative then -y-c else y-c
  left_inv x := by cases negative <;> simp
  right_inv y := by cases negative <;> simp

theorem intStep_neg (x : F3) : intStep (-x)= -intStep x := by
  fin_cases x <;> decide

theorem signedShift_step (negative : Bool) (c x : F3) :
    intStep (signedShift negative c x)=(if negative then (-1:ℤ) else 1)*intStep (c+x) := by
  cases negative with
  | false => simp [signedShift]
  | true =>
    change intStep (-(c+x))=(-1)*intStep (c+x)
    rw [intStep_neg]
    ring

/-- Literal offsets and either endpoint orientation are paid by constructed alphabet permutations. -/
theorem literal_signed_shift_atom (n : ℕ) (negative : Fin n → Bool) (offset : Fin n → F3) (k : ℤ) :
    mean (fun w : Cube F3 n => if
      (∑ i, (if negative i then (-1:ℤ) else 1)*intStep (offset i+w i))=k then (1:ℝ) else 0)
      ≤1/Real.sqrt ((n:ℝ)+1) := by
  have h := permuted_ternary_atom n (fun i => signedShift (negative i) (offset i)) k
  simpa only [signedShift_step] using h

/-- Exact agreement with the already formalized ordinary-Hamming increment table. -/
theorem intStep_real (x : F3) : (intStep x : ℝ)=increment x := by
  fin_cases x <;> simp +decide [intStep,increment]

theorem literal_real_increment_atom (n : ℕ) (negative : Fin n → Bool) (offset : Fin n → F3) (k : ℤ) :
    mean (fun w : Cube F3 n => if
      (∑ i, (if negative i then (-1:ℝ) else 1)*increment (offset i+w i))=(k:ℝ) then (1:ℝ) else 0)
      ≤1/Real.sqrt ((n:ℝ)+1) := by
  have he (w : Cube F3 n) :
      (∑ i, (if negative i then (-1:ℝ) else 1)*increment (offset i+w i)) =
      ((∑ i, (if negative i then (-1:ℤ) else 1)*intStep (offset i+w i)) : ℤ) := by
    push_cast
    simp only [intStep_real]
  simp_rw [he,Int.cast_inj]
  exact literal_signed_shift_atom n negative offset k

theorem zero_steps_atom_one : atomMass 0 0=1 := by simp [atomMass_zero,delta]

theorem one_step_center_third : atomMass 1 0=1/3 := by
  rw [atomMass_eq_iterate]
  norm_num [pIter,P,delta]

theorem three_steps_atom_sharp : atomMass 3 0=7/27 := by
  rw [atomMass_eq_iterate]
  exact three_step_center

theorem lazy_one_step_center_half : qIter 1 delta 0=1/2 := by norm_num [qIter,Q,delta]

end Campaign.TernaryAtom
