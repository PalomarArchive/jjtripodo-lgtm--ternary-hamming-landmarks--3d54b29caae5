module
public import Herbst
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.FiniteConcentration
open scoped BigOperators

noncomputable def tailMass {A : Type*} [Fintype A] (F : A → ℝ) (a : ℝ) : ℝ :=
  mean (fun w => if a≤F w then 1 else 0)

/-- This is literally the uniform fraction of the original finite sample space. -/
theorem tailMass_card {A : Type*} [Fintype A] (F : A → ℝ) (a : ℝ) :
    tailMass F a = ((Finset.univ.filter (fun w => a≤F w)).card : ℝ) / Fintype.card A := by
  classical
  simp [tailMass,mean]

theorem finite_chernoff {A : Type*} [Fintype A] [Nonempty A] (F : A → ℝ)
    (a t : ℝ) (ht : 0≤t) : tailMass F a ≤ Real.exp (-t*a)*mgf F t := by
  have hp (w : A) : (if a≤F w then (1:ℝ) else 0) ≤ Real.exp (t*(F w-a)) := by
    split_ifs with hw
    · exact Real.one_le_exp (mul_nonneg ht (sub_nonneg.mpr hw))
    · exact (Real.exp_pos _).le
  have he (w : A) : Real.exp (t*(F w-a)) = Real.exp (-t*a)*Real.exp (t*F w) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    tailMass F a ≤ mean (fun w => Real.exp (t*(F w-a))) := mean_mono _ _ hp
    _ = mean (fun w => Real.exp (-t*a)*Real.exp (t*F w)) := mean_congr _ _ he
    _ = Real.exp (-t*a)*mgf F t := mean_const_mul _ _

theorem product_mgf_bound {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    (F : Cube A n → ℝ) (v t : ℝ) (ht : 0≤t)
    (hvar : ∀ w, (∑ i : Fin n, (F w-coordinateMin F i w)^2) ≤ v) :
    mgf F t ≤ Real.exp (t*mean F+t^2*v/2) := by
  have hb := Real.exp_le_exp.mpr (logMGF_bound n F v t ht hvar)
  simpa [logMGF,Real.exp_log (mgf_pos F t)] using hb

/-- The actual centered MGF, rather than an assumed sub-Gaussian certificate. -/
theorem centered_product_mgf {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    (F : Cube A n → ℝ) (v t : ℝ) (ht : 0≤t)
    (hvar : ∀ w, (∑ i : Fin n, (F w-coordinateMin F i w)^2) ≤ v) :
    mean (fun w => Real.exp (t*(F w-mean F))) ≤ Real.exp (t^2*v/2) := by
  have he (w : Cube A n) : Real.exp (t*(F w-mean F)) = Real.exp (-t*mean F)*Real.exp (t*F w) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mean_congr _ _ he, mean_const_mul]
  have hb := mul_le_mul_of_nonneg_left (product_mgf_bound n F v t ht hvar) (Real.exp_pos (-t*mean F)).le
  convert hb using 1 <;> first
  | rfl
  | (rw [← Real.exp_add]; congr 1; ring)

theorem product_chernoff_bound {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    (F : Cube A n → ℝ) (v u t : ℝ) (ht : 0≤t)
    (hvar : ∀ w, (∑ i : Fin n, (F w-coordinateMin F i w)^2) ≤ v) :
    tailMass F (mean F+u) ≤ Real.exp (t^2*v/2-t*u) := by
  have hc := finite_chernoff F (mean F+u) t ht
  have hm := mul_le_mul_of_nonneg_left (product_mgf_bound n F v t ht hvar)
    (Real.exp_pos (-t*(mean F+u))).le
  have hb := hc.trans hm
  convert hb using 1 <;> first
  | rfl
  | (rw [← Real.exp_add]; congr 1; ring)

/-- COMPLETE finite uniform-product one-sided coordinate-minimum concentration.
All entropy, product, differential and finite Markov joins are proved upstream. -/
theorem finite_product_concentration {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    (F : Cube A n → ℝ) (v u : ℝ) (hv : 0<v) (hu : 0≤u)
    (hvar : ∀ w, (∑ i : Fin n, (F w-coordinateMin F i w)^2) ≤ v) :
    ((Finset.univ.filter (fun w => mean F+u≤F w)).card : ℝ) / Fintype.card (Cube A n)
      ≤ Real.exp (-(u^2)/(2*v)) := by
  have hb := product_chernoff_bound n F v u (u/v) (div_nonneg hu hv.le) hvar
  rw [tailMass_card] at hb
  convert hb using 1
  congr 1
  field_simp
  ring

end Campaign.FiniteConcentration
