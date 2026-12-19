module
public import ProductExpEntropy
public import Mathlib.Analysis.Calculus.Deriv.Slope
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.FiniteConcentration
open scoped BigOperators

noncomputable def mgf {A : Type*} [Fintype A] (F : A → ℝ) (t : ℝ) : ℝ :=
  mean (fun a => Real.exp (t*F a))

noncomputable def mgfPrime {A : Type*} [Fintype A] (F : A → ℝ) (t : ℝ) : ℝ :=
  mean (fun a => Real.exp (t*F a)*F a)

noncomputable def logMGF {A : Type*} [Fintype A] (F : A → ℝ) (t : ℝ) : ℝ := Real.log (mgf F t)

noncomputable def logMGFPrime {A : Type*} [Fintype A] (F : A → ℝ) (t : ℝ) : ℝ := mgfPrime F t/mgf F t

theorem mgf_pos {A : Type*} [Fintype A] [Nonempty A] (F : A → ℝ) (t : ℝ) : 0<mgf F t :=
  mean_pos _ (fun _ => Real.exp_pos _)

@[simp] theorem mgf_zero {A : Type*} [Fintype A] [Nonempty A] (F : A → ℝ) : mgf F 0 = 1 := by
  simp [mgf]

@[simp] theorem mgfPrime_zero {A : Type*} [Fintype A] [Nonempty A] (F : A → ℝ) : mgfPrime F 0 = mean F := by
  simp [mgfPrime]

@[simp] theorem logMGF_zero {A : Type*} [Fintype A] [Nonempty A] (F : A → ℝ) : logMGF F 0 = 0 := by
  simp [logMGF]

@[simp] theorem logMGFPrime_zero {A : Type*} [Fintype A] [Nonempty A] (F : A → ℝ) : logMGFPrime F 0 = mean F := by
  simp [logMGFPrime]

theorem hasDerivAt_mgf {A : Type*} [Fintype A] (F : A → ℝ) (t : ℝ) : HasDerivAt (mgf F) (mgfPrime F t) t := by
  unfold mgf mgfPrime mean
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro a _
  simpa using ((hasDerivAt_id t).mul_const (F a)).exp

theorem hasDerivAt_logMGF {A : Type*} [Fintype A] [Nonempty A] (F : A → ℝ) (t : ℝ) :
    HasDerivAt (logMGF F) (logMGFPrime F t) t := by
  exact (hasDerivAt_mgf F t).log (ne_of_gt (mgf_pos F t))

theorem exp_entropy_identity {A : Type*} [Fintype A] (F : A → ℝ) (t : ℝ) :
    entropy (fun a => Real.exp (t*F a)) = t*mgfPrime F t - mgf F t*logMGF F t := by
  unfold entropy mgf mgfPrime logMGF
  congr 1
  rw [← mean_const_mul]
  apply mean_congr
  intro a
  rw [Real.log_exp]
  ring

theorem logMGF_entropy_differential {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    (F : Cube A n → ℝ) (v t : ℝ) (ht : 0≤t)
    (hvar : ∀ w, (∑ i : Fin n, (F w-coordinateMin F i w)^2) ≤ v) :
    t*logMGFPrime F t-logMGF F t ≤ t^2*v/2 := by
  have hb := product_exp_entropy n F v t ht hvar
  rw [exp_entropy_identity] at hb
  have hm := mgf_pos F t
  apply (mul_le_mul_iff_right₀ hm).mp
  have heq : (t*logMGFPrime F t-logMGF F t)*mgf F t =
      t*mgfPrime F t-mgf F t*logMGF F t := by
    unfold logMGFPrime
    field_simp
  rw [mul_comm (mgf F t) _, mul_comm (mgf F t) _, heq]
  exact hb

end Campaign.FiniteConcentration
