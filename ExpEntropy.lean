module
public import Resampling
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.FiniteConcentration
open scoped BigOperators

theorem exp_negative_quadratic (t : ℝ) (ht : 0≤t) : Real.exp (-t)+t-1 ≤ t^2/2 := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => 1-y+y^2/2-Real.exp (-y))
      (x-1+Real.exp (-x)) x := by
    convert (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub ((hasDerivAt_id x).neg.exp) using 1 <;> first | rfl | (simp only [id_eq, Pi.neg_apply]; ring)
  have hnonneg : ∀ x : ℝ, 0≤x-1+Real.exp (-x) := by
    intro x
    have h := Real.add_one_le_exp (-x)
    linarith
  have hm := monotone_of_hasDerivAt_nonneg hd hnonneg
  have hb := hm ht
  norm_num at hb
  linarith

/-- Coordinate exponential-entropy bound from an ACTUAL lower bound on that coordinate fiber. -/
theorem exp_entropy_lower_bound {A : Type*} [Fintype A] [Nonempty A]
    (F : A → ℝ) (m lam : ℝ) (hm : ∀ a, m≤F a) (hlam : 0≤lam) :
    entropy (fun a => Real.exp (lam*F a)) ≤
      (lam^2/2) * mean (fun a => Real.exp (lam*F a) * (F a-m)^2) := by
  let Z : A → ℝ := fun a => Real.exp (lam*F a)
  let E : ℝ := mean Z
  have hE : 0<E := mean_pos Z (fun a => Real.exp_pos _)
  have hrel := relative_log_bound E (Real.exp (lam*m)) hE (Real.exp_pos _)
  rw [Real.log_exp] at hrel
  have he (a : A) : Z a * Real.exp (-lam*(F a-m)) = Real.exp (lam*m) := by
    dsimp [Z]
    rw [← Real.exp_add]
    congr 1
    ring
  have hpoint (a : A) : Z a*(lam*(F a-m)-1+Real.exp (-lam*(F a-m))) =
      Z a*(lam*F a) - (lam*m)*Z a - Z a + Real.exp (lam*m) := by
    rw [mul_add, he]
    ring
  have hupper : entropy Z ≤ mean (fun a => Z a*(lam*(F a-m)-1+Real.exp (-lam*(F a-m)))) := by
    rw [mean_congr _ _ hpoint]
    simp only [mean_add,mean_sub,mean_const_mul,mean_const]
    unfold entropy
    have hzlog : mean (fun a => Z a*Real.log (Z a)) = mean (fun a => Z a*(lam*F a)) := by
      apply mean_congr
      intro a
      simp [Z]
    rw [hzlog]
    change _ - E*Real.log E ≤ _-(lam*m)*E-E+Real.exp (lam*m)
    nlinarith
  have hquad (a : A) : Z a*(lam*(F a-m)-1+Real.exp (-lam*(F a-m))) ≤
      (lam^2/2)*(Z a*(F a-m)^2) := by
    have hd : 0≤lam*(F a-m) := mul_nonneg hlam (sub_nonneg.mpr (hm a))
    have hb := exp_negative_quadratic (lam*(F a-m)) hd
    have hz : 0≤Z a := (Real.exp_pos _).le
    have hp := mul_le_mul_of_nonneg_left hb hz
    simp only [neg_mul]
    convert hp using 1 <;> first | rfl | ring
  exact hupper.trans ((mean_mono _ _ hquad).trans_eq (mean_const_mul _ _))

end Campaign.FiniteConcentration
