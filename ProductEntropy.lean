module
public import EntropyTensor
@[expose] public section

namespace Campaign.FiniteConcentration
open scoped BigOperators

abbrev Cube (A : Type*) (n : ℕ) := Fin n → A

theorem mean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    mean (fun a => f (e a)) = mean f := by
  unfold mean
  rw [Equiv.sum_comp e f, Fintype.card_congr e]

theorem entropy_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    entropy (fun a => f (e a)) = entropy f := by
  unfold entropy
  rw [mean_equiv e f, mean_equiv e (fun b => f b*Real.log (f b))]

theorem mean_sum {A I : Type*} [Fintype A] [Fintype I] (f : I → A → ℝ) :
    mean (fun a => ∑ i, f i a) = ∑ i, mean (f i) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

theorem mean_cons {A : Type*} [Fintype A] {n : ℕ} (f : Cube A (n+1) → ℝ) :
    mean f = mean (fun a => mean (fun b => f (Fin.cons a b))) := by
  rw [← mean_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f, mean_prod]
  rfl

noncomputable def coordinateEntropy {A : Type*} [Fintype A] {n : ℕ}
    (f : Cube A n → ℝ) (i : Fin n) (w : Cube A n) : ℝ :=
  entropy (fun a => f (Function.update w i a))

/-- Full finite-product entropy tensorization with literal coordinate replacement. -/
theorem entropy_tensor_product {A : Type*} [Fintype A] [Nonempty A]
    (n : ℕ) (f : Cube A n → ℝ) (hf : ∀ w, 0<f w) :
    entropy f ≤ mean (fun w => ∑ i : Fin n, coordinateEntropy f i w) := by
  induction n with
  | zero =>
    have hconst : f = fun _ : Cube A 0 => f Fin.elim0 := by
      funext w
      congr 1
      exact Subsingleton.elim w Fin.elim0
    rw [hconst]
    simp [entropy, coordinateEntropy, mean_const]
  | succ n ih =>
    have ht := entropy_tensor_two (fun a (b : Cube A n) => f (Fin.cons a b)) (fun a b => hf _)
    have hent : entropy (fun ab : A × Cube A n => f (Fin.cons ab.1 ab.2)) = entropy f :=
      entropy_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f
    rw [hent] at ht
    have hind : mean (fun a => entropy (fun b : Cube A n => f (Fin.cons a b))) ≤
        mean (fun a => mean (fun b : Cube A n =>
          ∑ i : Fin n, coordinateEntropy (fun b => f (Fin.cons a b)) i b)) := by
      apply mean_mono
      intro a
      exact ih _ (fun b => hf _)
    have hdecomp : mean (fun w => ∑ i : Fin (n+1), coordinateEntropy f i w) =
        mean (fun b : Cube A n => entropy (fun a => f (Fin.cons a b))) +
        mean (fun a => mean (fun b : Cube A n =>
          ∑ i : Fin n, coordinateEntropy (fun b => f (Fin.cons a b)) i b)) := by
      rw [mean_cons]
      simp only [Fin.sum_univ_succ, coordinateEntropy, Fin.update_cons_zero, ← Fin.cons_update,
        mean_add, mean_const]
    rw [hdecomp]
    linarith

end Campaign.FiniteConcentration
