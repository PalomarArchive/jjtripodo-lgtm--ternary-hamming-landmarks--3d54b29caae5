module
public import GaussianMean
public import Resampling
@[expose] public section

namespace Campaign.GaussianBudget
open scoped BigOperators
open Campaign.FiniteConcentration

noncomputable def rowValue {R I A : Type*} [Fintype I]
    (D : R → (I × Fin 2) → ℝ) (T : R → ℝ) (phase : A → Fin 2 → ℝ) (w : I → A) (r : R) : ℝ :=
  applyD D (fun c => phase (w c.1) c.2) r + T r

noncomputable def phaseStatistic {R I A : Type*} [Fintype R] [Fintype I]
    (D : R → (I × Fin 2) → ℝ) (T : R → ℝ) (phase : A → Fin 2 → ℝ) (b : ℝ) (w : I → A) : ℝ :=
  gaussianMean b (rowValue D T phase w)

theorem rowValue_update {R I A : Type*} [Fintype I] [DecidableEq I]
    (D : R → (I × Fin 2) → ℝ) (T : R → ℝ) (phase : A → Fin 2 → ℝ)
    (w : I → A) (i : I) (a : A) (r : R) :
    rowValue D T phase (Function.update w i a) r = rowValue D T phase w r +
      applyD (fun r t => D r (i,t)) (fun t => phase a t-phase (w i) t) r := by
  have hp (j : I) :
      (∑ t : Fin 2, D r (j,t)*phase (Function.update w i a j) t) -
      (∑ t : Fin 2, D r (j,t)*phase (w j) t) =
      if j=i then ∑ t : Fin 2, D r (i,t)*(phase a t-phase (w i) t) else 0 := by
    by_cases h : j=i
    · subst j
      simp [Finset.sum_sub_distrib,mul_sub]
    · simp [h]
  have hs := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hp j)
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  simp only [rowValue,applyD,Fintype.sum_prod_type]
  linarith

/-- Every literal phase-coordinate replacement has a proved squared-change budget. -/
theorem phase_update_sq {R I A : Type*} [Fintype R] [Nonempty R] [Fintype I] [DecidableEq I]
    (D : R → (I × Fin 2) → ℝ) (T : R → ℝ) (phase : A → Fin 2 → ℝ)
    (hphase : ∀ a a', (∑ t : Fin 2, (phase a t-phase a' t)^2)≤4)
    (c b : ℝ) (hc : 0≤c) (hb : 0≤b)
    (hgram : ∀ i j, (∑ r, D r i*D r j)=if i=j then c else 0)
    (w : I → A) (i : I) (a : A) :
    (phaseStatistic D T phase b w-phaseStatistic D T phase b (Function.update w i a))^2 ≤
      8*(∑ t : Fin 2, (gradient D b (rowValue D T phase w) (i,t))^2) +
        32*(b*c/Fintype.card R)^2 := by
  let z := rowValue D T phase w
  let delta := fun t => phase a t-phase (w i) t
  let E := fun r t => D r (i,t)
  have hg : ∀ t s, (∑ r, E r t*E r s)=if t=s then c else 0 := by
    intro t s
    simpa [E] using hgram (i,t) (i,s)
  have hrow : rowValue D T phase (Function.update w i a)=fun r => z r+applyD E delta r := by
    funext r
    exact rowValue_update D T phase w i a r
  have ht := mean_gaussian_taylor b hb z (applyD E delta)
  rw [mean_linear_gradient] at ht
  have hm : mean (fun r => (applyD E delta r)^2)=c*(∑ t, (delta t)^2)/Fintype.card R := by
    unfold mean
    rw [gram_energy E c hg]
  rw [hm] at ht
  have hq : 0≤b*c/Fintype.card R := by positivity
  have hd : (∑ t, (delta t)^2)≤4 := hphase a (w i)
  have hr : b*(c*(∑ t, (delta t)^2)/Fintype.card R)≤4*(b*c/Fintype.card R) := by
    convert mul_le_mul_of_nonneg_left hd hq using 1 <;> ring
  have ht' := ht.trans hr
  have hl := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (gradient E b z) delta
  have hgn : 0≤∑ t, (gradient E b z t)^2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have hl' := hl.trans (mul_le_mul_of_nonneg_left hd hgn)
  have hrem : (gaussianMean b (fun r => z r+applyD E delta r)-gaussianMean b z-
      ∑ t, gradient E b z t*delta t)^2 ≤ (4*(b*c/Fintype.card R))^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ht'
  change (gaussianMean b z-gaussianMean b (rowValue D T phase (Function.update w i a)))^2 ≤ _
  rw [hrow]
  have hge : gradient E b z=fun t => gradient D b z (i,t) := rfl
  rw [hge] at hl' hrem
  nlinarith [sq_nonneg (gaussianMean b (fun r => z r+applyD E delta r)-gaussianMean b z-
    2*(∑ t, gradient D b z (i,t)*delta t))]

end Campaign.GaussianBudget
