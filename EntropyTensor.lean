module
public import FiniteMean
@[expose] public section

namespace Campaign.FiniteConcentration
open scoped BigOperators

/-- Actual two-block entropy tensorization, derived from the elementary relative-log inequality. -/
theorem entropy_tensor_two {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : A → B → ℝ) (hf : ∀ a b, 0<f a b) :
    entropy (fun ab : A × B => f ab.1 ab.2) ≤
      mean (fun a => entropy (f a)) + mean (fun b => entropy (fun a => f a b)) := by
  let r : A → ℝ := fun a => mean (f a)
  let c : B → ℝ := fun b => mean (fun a => f a b)
  let m : ℝ := mean r
  have hr (a) : 0<r a := mean_pos _ (hf a)
  have hc (b) : 0<c b := mean_pos _ (fun a => hf a b)
  have hm : 0<m := mean_pos _ hr
  have hcm : mean c=m := mean_comm (fun b a => f a b)
  have hpt (a : A) (b : B) :
      f a b - r a*c b/m ≤ f a b*Real.log (f a b) -
        f a b*Real.log (r a) - f a b*Real.log (c b) + f a b*Real.log m := by
    have hb := relative_log_bound (f a b) (r a*c b/m) (hf a b) (div_pos (mul_pos (hr a) (hc b)) hm)
    rw [Real.log_div (ne_of_gt (mul_pos (hr a) (hc b))) (ne_of_gt hm),
      Real.log_mul (ne_of_gt (hr a)) (ne_of_gt (hc b))] at hb
    nlinarith
  have havg := mean_mono _ _ (fun a => mean_mono _ _ (hpt a))
  have hcross : mean (fun a => mean (fun b => r a*c b/m)) = m := by
    simp only [mean_div_const, mean_const_mul, mean_mul_const]
    rw [hcm]
    change m*m/m=m
    field_simp
  have hrow : mean (fun a => mean (fun b => f a b*Real.log (r a))) =
      mean (fun a => r a*Real.log (r a)) := by simp only [mean_mul_const]; rfl
  have hcol : mean (fun a => mean (fun b => f a b*Real.log (c b))) =
      mean (fun b => c b*Real.log (c b)) := by
    rw [mean_comm]
    simp only [mean_mul_const]
    rfl
  have hlin : mean (fun a => mean (fun b => f a b*Real.log m)) = m*Real.log m := by
    simp only [mean_mul_const]
    rfl
  have hbase : mean (fun a => mean (fun b => f a b)) = m := rfl
  have hexpand :
      mean (fun a => mean (fun b => f a b - r a*c b/m)) ≤
      mean (fun a => mean (fun b => f a b*Real.log (f a b) -
        f a b*Real.log (r a) - f a b*Real.log (c b) + f a b*Real.log m)) := havg
  simp only [mean_sub,mean_add] at hexpand
  rw [hbase,hcross,hrow,hcol,hlin] at hexpand
  unfold entropy
  simp only [mean_sub,mean_prod]
  rw [mean_comm (fun b a => f a b*Real.log (f a b))]
  change mean (fun a => mean (fun b => f a b*Real.log (f a b))) - m*Real.log m ≤
    (mean (fun a => mean (fun b => f a b*Real.log (f a b))) - mean (fun a => r a*Real.log (r a))) +
    (mean (fun a => mean (fun b => f a b*Real.log (f a b))) - mean (fun b => c b*Real.log (c b)))
  linarith

end Campaign.FiniteConcentration
