module
public import ExpEntropy
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.FiniteConcentration
open scoped BigOperators

/-- Full finite uniform-product exponential entropy bound from the actual one-sided
coordinate-minimum squared differences. Tensorization and resampling are discharged. -/
theorem product_exp_entropy {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    (F : Cube A n → ℝ) (v lam : ℝ) (hlam : 0≤lam)
    (hvar : ∀ w, (∑ i : Fin n, (F w-coordinateMin F i w)^2) ≤ v) :
    entropy (fun w => Real.exp (lam*F w)) ≤
      (lam^2*v/2) * mean (fun w => Real.exp (lam*F w)) := by
  let Z : Cube A n → ℝ := fun w => Real.exp (lam*F w)
  let G : Fin n → Cube A n → ℝ := fun i w => Z w*(F w-coordinateMin F i w)^2
  have hcoord (i : Fin n) (w : Cube A n) : coordinateEntropy Z i w ≤
      (lam^2/2)*mean (fun a => G i (Function.update w i a)) := by
    have hb := exp_entropy_lower_bound (fun a => F (Function.update w i a))
      (coordinateMin F i w) lam (fun a => minimum_le _ a) hlam
    simpa only [coordinateEntropy,Z,G,coordinateMin_update] using hb
  have ht := entropy_tensor_product n Z (fun w => Real.exp_pos _)
  have hnonneg : 0≤lam^2/2 := by positivity
  have hfinal : mean (fun w => Z w*∑ i : Fin n, (F w-coordinateMin F i w)^2) ≤ v*mean Z := by
    calc
      _ ≤ mean (fun w => v*Z w) := mean_mono _ _ (fun w => by
        have h := mul_le_mul_of_nonneg_left (hvar w) (Real.exp_pos (lam*F w)).le
        simpa only [Z,mul_comm] using h)
      _ = _ := mean_const_mul _ _
  calc
    entropy (fun w => Real.exp (lam*F w)) ≤ mean (fun w => ∑ i, coordinateEntropy Z i w) := ht
    _ = ∑ i : Fin n, mean (coordinateEntropy Z i) := mean_sum _
    _ ≤ ∑ i : Fin n, mean (fun w => (lam^2/2)*mean (fun a => G i (Function.update w i a))) := by
      apply Finset.sum_le_sum
      intro i _
      exact mean_mono _ _ (hcoord i)
    _ = (lam^2/2)*∑ i : Fin n, mean (G i) := by
      simp_rw [mean_const_mul,mean_resample]
      rw [Finset.mul_sum]
    _ = (lam^2/2)*mean (fun w => Z w*∑ i : Fin n, (F w-coordinateMin F i w)^2) := by
      rw [← mean_sum]
      congr 1
      apply mean_congr
      intro w
      exact (Finset.mul_sum _ _ _).symm
    _ ≤ (lam^2/2)*(v*mean Z) := mul_le_mul_of_nonneg_left hfinal hnonneg
    _ = (lam^2*v/2) * mean (fun w => Real.exp (lam*F w)) := by dsimp [Z]; ring

end Campaign.FiniteConcentration
