module
public import SliceExpectation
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

noncomputable def actualTie {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n)) (offset : Vec l → J → F3)
    (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) (w : (Vec l × J) → F3) : ℝ :=
  mean (fun r : RowIndex (l+n) => if
    T r+signedSum (negative (head r.1)) (rowOffset g columns offset r) (fun j => w (head r.1,j))=0 then 1 else 0)

noncomputable def badTieMass {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n)) (offset : Vec l → J → F3)
    (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) : ℝ :=
  mean (fun w : (Vec l × J) → F3 => if (5/16:ℝ)<actualTie g columns offset negative T w then 1 else 0)

theorem actualTie_le_actualGaussian {l n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n)) (offset : Vec l → J → F3)
    (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) (w : (Vec l × J) → F3) :
    actualTie g columns offset negative T w≤
      actualGaussian g columns offset (fun a j => orientation (negative a j)) (fun r => (T r:ℝ)) w := by
  unfold actualTie actualGaussian phaseStatistic gaussianMean
  apply mean_mono
  intro r
  rw [actual_row_signed]
  split_ifs with h
  · rw [h]; norm_num [gaussian]
  · exact (Real.exp_pos _).le

/-- COMPLETE large-s phase tail on the original physical rows; no expectation hypothesis. -/
theorem large_actual_phase_tail {l n : ℕ} {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (hJ : 400≤Fintype.card J) (g : Phases (l+n)) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : Vec l → J → F3) (negative : Vec l → J → Bool) (T : RowIndex (l+n) → ℤ) :
    badTieMass g columns offset negative T≤Real.exp (-((3:ℝ)^l*Fintype.card J)/41164800) := by
  let F := actualGaussian g columns offset (fun a j => orientation (negative a j)) (fun r => (T r:ℝ))
  let v : ℝ := 80400/((3:ℝ)^l*Fintype.card J)
  have hv : 0<v := by dsimp [v]; positivity
  have he : mean F≤1/4 := actual_gaussian_mean_le_quarter hJ g columns offset negative T
  have hvar (w : (Vec l × J) → F3) : (∑ i, (F w-blockMinimum F i w)^2)≤v :=
    actual_triangular_energy g columns hinj offset (fun a j => orientation (negative a j))
      (fun a j => orientation_sq (negative a j)) (fun r => (T r:ℝ)) w
  have ht := indexed_concentration F v (1/16) hv (by norm_num) hvar
  have hp : badTieMass g columns offset negative T≤tailMass F (mean F+1/16) := by
    apply mean_mono
    intro w
    by_cases hb : (5/16:ℝ)<actualTie g columns offset negative T w
    · have hz := actualTie_le_actualGaussian g columns offset negative T w
      have hf : mean F+1/16≤F w := by change actualTie g columns offset negative T w≤F w at hz; linarith
      rw [if_pos hb,if_pos hf]
    · rw [if_neg hb]
      split_ifs <;> norm_num
  have hden : (3:ℝ)^l*(Fintype.card J:ℝ)≠0 := by positivity
  have ha : -((1/16:ℝ)^2)/(2*v)= -((3:ℝ)^l*Fintype.card J)/41164800 := by
    dsimp [v]
    field_simp
    ring
  rw [ha] at ht
  exact hp.trans ht

end Campaign.PhaseTail
