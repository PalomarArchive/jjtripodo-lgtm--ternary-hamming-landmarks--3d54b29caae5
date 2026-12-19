module
public import ActualWalk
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

theorem p_center_antitone : Antitone (fun n : ℕ => pIter n delta 0) := by
  apply antitone_nat_of_succ_le
  intro n
  have hs := pIter_symmetricUnimodal n delta_symmetricUnimodal
  have hm := hs.1 1
  have h01 := hs.2 0
  norm_num only [Nat.cast_zero,zero_add] at h01
  change P (pIter n delta) 0≤pIter n delta 0
  simp only [P,zero_sub,zero_add]
  nlinarith

theorem three_step_center : pIter 3 delta 0=7/27 := by norm_num [pIter,P,delta]

/-- The exact small-s constant holds at every later length, not only enumerated lengths. -/
theorem ternary_atom_le_seven_twentyseven (n : ℕ) (hn : 3≤n) (k : ℤ) : atomMass n k≤7/27 := by
  rw [atomMass_eq_iterate]
  calc
    pIter n delta k ≤ pIter n delta 0 := symmetric_max (pIter_symmetricUnimodal n delta_symmetricUnimodal) k
    _ ≤ pIter 3 delta 0 := p_center_antitone hn
    _ = 7/27 := three_step_center

/-- Independent original coordinates can have arbitrary individually specified alphabet permutations. -/
def coordinatePermutation (n : ℕ) (e : Fin n → (F3 ≃ F3)) : Cube F3 n ≃ Cube F3 n where
  toFun w i := e i (w i)
  invFun w i := (e i).symm (w i)
  left_inv w := by funext i; exact (e i).symm_apply_apply (w i)
  right_inv w := by funext i; exact (e i).apply_symm_apply (w i)

theorem permuted_atomMass (n : ℕ) (e : Fin n → (F3 ≃ F3)) (k : ℤ) :
    mean (fun w : Cube F3 n => if (∑ i, intStep (e i (w i)))=k then (1:ℝ) else 0)=atomMass n k := by
  exact mean_equiv (coordinatePermutation n e) (fun w => if walk n w=k then 1 else 0)

theorem permuted_ternary_atom (n : ℕ) (e : Fin n → (F3 ≃ F3)) (k : ℤ) :
    mean (fun w : Cube F3 n => if (∑ i, intStep (e i (w i)))=k then (1:ℝ) else 0)
      ≤1/Real.sqrt ((n:ℝ)+1) := by
  rw [permuted_atomMass,atomMass_eq_iterate]
  exact ternary_operator_atom_bound n k

/-- An arbitrary fixed integer translation does not change the all-atom conclusion. -/
theorem translated_permuted_zero (n : ℕ) (e : Fin n → (F3 ≃ F3)) (T : ℤ) :
    mean (fun w : Cube F3 n => if T+(∑ i, intStep (e i (w i)))=0 then (1:ℝ) else 0)
      ≤1/Real.sqrt ((n:ℝ)+1) := by
  have he (w : Cube F3 n) : (if T+(∑ i, intStep (e i (w i)))=0 then (1:ℝ) else 0)=
      if (∑ i, intStep (e i (w i))) = -T then 1 else 0 := by
    congr 1
    apply propext
    omega
  rw [mean_congr _ _ he]
  exact permuted_ternary_atom n e (-T)

end Campaign.TernaryAtom
