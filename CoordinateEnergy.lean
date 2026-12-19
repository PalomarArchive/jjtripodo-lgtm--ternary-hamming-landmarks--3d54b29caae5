module
public import PhaseUpdates
@[expose] public section

namespace Campaign.GaussianBudget
open scoped BigOperators
open Campaign.FiniteConcentration

noncomputable def blockMinimum {I A : Type*} [Fintype A] [Nonempty A] [DecidableEq I]
    (F : (I → A) → ℝ) (i : I) (w : I → A) : ℝ :=
  minimum (fun a => F (Function.update w i a))

/-- Complete Gaussian/Gram/finite-phase coordinate-minimum budget.
Neither a gradient bound nor a Hessian bound nor this energy estimate is assumed. -/
theorem gaussian_coordinate_energy {R I A : Type*}
    [Fintype R] [Nonempty R] [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (D : R → (I × Fin 2) → ℝ) (T : R → ℝ) (phase : A → Fin 2 → ℝ)
    (hphase : ∀ a a', (∑ t : Fin 2, (phase a t-phase a' t)^2)≤4)
    (c b : ℝ) (hc : 0≤c) (hb : 0≤b)
    (hgram : ∀ i j, (∑ r, D r i*D r j)=if i=j then c else 0)
    (w : I → A) :
    let F := phaseStatistic D T phase b
    (∑ i, (F w-blockMinimum F i w)^2) ≤
      8*(b*c/Fintype.card R)+32*Fintype.card I*(b*c/Fintype.card R)^2 := by
  dsimp only
  let F := phaseStatistic D T phase b
  have hp (i : I) : (F w-blockMinimum F i w)^2 ≤
      8*(∑ t : Fin 2, (gradient D b (rowValue D T phase w) (i,t))^2) +
        32*(b*c/Fintype.card R)^2 := by
    exact phase_update_sq D T phase hphase c b hc hb hgram w i
      (Classical.choose (Finset.exists_min_image Finset.univ (fun a => F (Function.update w i a)) Finset.univ_nonempty))
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have hg := gaussian_gradient_energy D c b hc hb hgram (rowValue D T phase w)
  rw [Fintype.sum_prod_type] at hg
  change (∑ i, (F w-blockMinimum F i w)^2)≤_
  nlinarith

end Campaign.GaussianBudget
