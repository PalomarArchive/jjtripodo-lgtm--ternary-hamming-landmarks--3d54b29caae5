module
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
open Campaign.FiniteConcentration Campaign.GaussianBudget

noncomputable def sliceStatistic {I A : Type*} [Fintype I] (f : I → A → ℝ) (w : I → A) : ℝ :=
  mean (fun i => f i (w i))

theorem slice_update_difference {I A : Type*} [Fintype I] [DecidableEq I]
    (f : I → A → ℝ) (w : I → A) (i : I) (a : A) :
    sliceStatistic f w-sliceStatistic f (Function.update w i a)=
      (f i (w i)-f i a)/Fintype.card I := by
  unfold sliceStatistic mean
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  have hp (j : I) : f j (w j)-f j (Function.update w i a j)=if j=i then f i (w i)-f i a else 0 := by
    by_cases h : j=i <;> simp [h]
  simp_rw [hp]
  simp

/-- The small-s coordinate budget is constructed from actual independent bounded prefix slices. -/
theorem separated_slice_energy {I A : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype A] [Nonempty A] (f : I → A → ℝ) (hf : ∀ i a, 0≤f i a ∧ f i a≤1) (w : I → A) :
    (∑ i, (sliceStatistic f w-blockMinimum (sliceStatistic f) i w)^2)≤1/(Fintype.card I:ℝ) := by
  have hn := card_pos_real I
  have hp (i : I) (a : A) :
      (sliceStatistic f w-sliceStatistic f (Function.update w i a))^2≤1/(Fintype.card I:ℝ)^2 := by
    rw [slice_update_difference,div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have h1 := hf i (w i)
    have h2 := hf i a
    nlinarith
  have hm (i : I) : (sliceStatistic f w-blockMinimum (sliceStatistic f) i w)^2≤1/(Fintype.card I:ℝ)^2 := by
    exact hp i (Classical.choose (Finset.exists_min_image Finset.univ
      (fun a => sliceStatistic f (Function.update w i a)) Finset.univ_nonempty))
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hm i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have he : (Fintype.card I:ℝ)*(1/(Fintype.card I:ℝ)^2)=1/(Fintype.card I:ℝ) := by field_simp
  rw [he] at h
  exact h

theorem sliceStatistic_mean {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (f : I → A → ℝ) : mean (sliceStatistic f)=mean (fun i => mean (f i)) := by
  unfold sliceStatistic
  rw [mean_comm]
  apply mean_congr
  intro i
  exact mean_eval i (f i)

end Campaign.PhaseTail
