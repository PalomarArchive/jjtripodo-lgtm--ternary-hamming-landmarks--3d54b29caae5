module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Campaign.FiniteConcentration
open scoped BigOperators

noncomputable def mean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

noncomputable def entropy {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  mean (fun a => f a * Real.log (f a)) - mean f * Real.log (mean f)

theorem card_pos_real (A : Type*) [Fintype A] [Nonempty A] : 0 < (Fintype.card A : ℝ) := by
  exact_mod_cast Fintype.card_pos

@[simp] theorem mean_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    mean (fun _ : A => c) = c := by
  unfold mean
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn := ne_of_gt (card_pos_real A)
  field_simp

@[simp] theorem mean_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    mean (fun a => f a+g a) = mean f+mean g := by simp [mean, Finset.sum_add_distrib, add_div]

@[simp] theorem mean_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    mean (fun a => f a-g a) = mean f-mean g := by simp [mean, Finset.sum_sub_distrib, sub_div]

@[simp] theorem mean_const_mul {A : Type*} [Fintype A] (f : A → ℝ) (c : ℝ) :
    mean (fun a => c*f a) = c*mean f := by simp [mean, ← Finset.mul_sum]; ring

@[simp] theorem mean_mul_const {A : Type*} [Fintype A] (f : A → ℝ) (c : ℝ) :
    mean (fun a => f a*c) = mean f*c := by simp [mean, ← Finset.sum_mul]; ring

@[simp] theorem mean_div_const {A : Type*} [Fintype A] (f : A → ℝ) (c : ℝ) :
    mean (fun a => f a/c) = mean f/c := by simp [div_eq_mul_inv]

theorem mean_congr {A : Type*} [Fintype A] (f g : A → ℝ) (h : ∀ a, f a=g a) : mean f=mean g := by
  unfold mean; congr 1; exact Finset.sum_congr rfl (fun a _ => h a)

theorem mean_mono {A : Type*} [Fintype A] (f g : A → ℝ) (h : ∀ a, f a≤g a) : mean f≤mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

theorem mean_pos {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (h : ∀ a, 0<f a) : 0<mean f := by
  apply div_pos _ (card_pos_real A)
  exact Finset.sum_pos (fun a _ => h a) Finset.univ_nonempty

theorem mean_nonneg {A : Type*} [Fintype A] (f : A → ℝ) (h : ∀ a, 0≤f a) : 0≤mean f := by
  exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

theorem mean_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    mean f = mean (fun a => mean (fun b => f (a,b))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.sum_div]
  ring

theorem mean_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    mean (fun a => mean (fun b => f a b)) = mean (fun b => mean (fun a => f a b)) := by
  simp only [mean]
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
  ring

theorem relative_log_bound (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    x-y ≤ x*(Real.log x-Real.log y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hx)] at h
  have hh := mul_le_mul_of_nonneg_left h hx.le
  have hd : x*(y/x)=y := by field_simp
  nlinarith

end Campaign.FiniteConcentration
