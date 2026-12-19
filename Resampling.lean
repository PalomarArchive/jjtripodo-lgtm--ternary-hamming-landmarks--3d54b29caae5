module
public import ProductEntropy
@[expose] public section

namespace Campaign.FiniteConcentration
open scoped BigOperators

/-- Uniform resampling of a literal coordinate preserves the actual product mean. -/
theorem mean_resample {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    (f : Cube A n → ℝ) (i : Fin n) :
    mean (fun w => mean (fun a => f (Function.update w i a))) = mean f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [mean_cons]
      simp only [Fin.update_cons_zero]
      have hinner :
          mean (fun b : Cube A n => mean (fun z => f (Fin.cons z b))) = mean f := by
        rw [mean_comm, ← mean_cons]
      simp_rw [hinner]
      exact mean_const _
    · rw [mean_cons, mean_cons f]
      simp only [← Fin.cons_update]
      apply mean_congr
      intro a
      exact ih (fun b => f (Fin.cons a b)) j

noncomputable def minimum {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) : ℝ :=
  f (Classical.choose (Finset.exists_min_image Finset.univ f Finset.univ_nonempty))

theorem minimum_le {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (a : A) : minimum f ≤ f a := by
  exact (Classical.choose_spec (Finset.exists_min_image Finset.univ f Finset.univ_nonempty)).2 a (Finset.mem_univ a)

noncomputable def coordinateMin {A : Type*} [Fintype A] [Nonempty A] {n : ℕ}
    (F : Cube A n → ℝ) (i : Fin n) (w : Cube A n) : ℝ :=
  minimum (fun a => F (Function.update w i a))

@[simp] theorem coordinateMin_update {A : Type*} [Fintype A] [Nonempty A] {n : ℕ}
    (F : Cube A n → ℝ) (i : Fin n) (w : Cube A n) (a : A) :
    coordinateMin F i (Function.update w i a) = coordinateMin F i w := by
  simp [coordinateMin, Function.update_idem]

theorem coordinateMin_le {A : Type*} [Fintype A] [Nonempty A] {n : ℕ}
    (F : Cube A n → ℝ) (i : Fin n) (w : Cube A n) : coordinateMin F i w ≤ F w := by
  have h := minimum_le (fun a => F (Function.update w i a)) (w i)
  simpa [coordinateMin] using h

end Campaign.FiniteConcentration
