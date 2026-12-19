module
public import ActualOccupancyUnion
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.OccupancyProbability
open scoped BigOperators
open Campaign.OccupancyExtraction
attribute [local instance] Classical.propDecidable

/-- The factorial payment comes from an actual nonnegative exponential-series term,
not a presumed asymptotic Stirling estimate. -/
theorem inverse_factorial_bound (h : ℕ) (hh : 0<h) :
    1/(h.factorial:ℝ)≤(3/(h:ℝ))^h := by
  have hf : (0:ℝ)<h.factorial := by exact_mod_cast h.factorial_pos
  have hhr : (0:ℝ)<h := by exact_mod_cast hh
  have he := Real.pow_div_factorial_le_exp (h:ℝ) (show (0:ℝ)≤h by positivity) h
  have h3 : Real.exp (h:ℝ)≤(3:ℝ)^h := by
    rw [show (h:ℝ)=(h:ℝ)*1 by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le h
  have hp := he.trans h3
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hhr h)).mpr
  simpa [div_eq_mul_inv,mul_comm] using hp

/-- Keep the factorial gain while coarsening the exact descending-factorial numerator. -/
theorem factorial_coefficient_bound (r h : ℕ) (hh : 0<h) :
    ((r.descFactorial (2*h):ℕ):ℝ)/(2^h*h.factorial)≤(3*(r:ℝ)^2/(2*(h:ℝ)))^h := by
  have hf : (0:ℝ)<h.factorial := by exact_mod_cast h.factorial_pos
  have hd : (r.descFactorial (2*h):ℝ)≤(r:ℝ)^(2*h) := by exact_mod_cast Nat.descFactorial_le_pow r (2*h)
  have hp := inverse_factorial_bound h hh
  calc
    (r.descFactorial (2*h):ℝ)/(2^h*h.factorial) ≤ (r:ℝ)^(2*h)/(2^h*h.factorial) :=
      div_le_div_of_nonneg_right hd (by positivity)
    _ = ((r:ℝ)^2/2)^h*(1/(h.factorial:ℝ)) := by rw [div_pow,pow_mul]; ring
    _ ≤ ((r:ℝ)^2/2)^h*(3/(h:ℝ))^h := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (3*(r:ℝ)^2/(2*(h:ℝ)))^h := by rw [← mul_pow]; congr 1; ring

theorem occupancy_base_bound (M r A h : ℕ) (hr3 : 3≤r) (hr : 2*r≤M) (hh : r≤6*h) :
    (3*(r:ℝ)^2/(2*(h:ℝ)))*((A:ℝ)/(M-r+1:ℕ))≤18*(A:ℝ)*r/M := by
  have hhr : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hMr : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hDr : (0:ℝ)<(M-r+1:ℕ) := by positivity
  have hrr : (r:ℝ)≤6*h := by exact_mod_cast hh
  have hMD : (M:ℝ)≤2*(M-r+1:ℕ) := by exact_mod_cast (show M≤2*(M-r+1) by omega)
  have h1 : 3*(r:ℝ)^2/(2*(h:ℝ))≤9*r := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*h)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hrr (show (0:ℝ)≤r by positivity)]
  have h2 : (A:ℝ)/(M-r+1:ℕ)≤2*A/M := by
    apply (div_le_div_iff₀ hDr hMr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hMD (show (0:ℝ)≤A by positivity)]
  calc
    _ ≤ (9*(r:ℝ))*(2*A/M) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 18*(A:ℝ)*r/M := by ring

/-- COMPLETE actual without-replacement bad-occupancy probability (written §5).
All extraction, ordered/unordered multiplicity, fixed-matching counting, and
factorial entropy payment are proved in the source closure. -/
theorem occupancy_probability {L : Type*} [Fintype L] {A B : ℕ}
    (hr3 : 3≤Fintype.card L) (hr : 2*Fintype.card L≤B*A) :
    (Fintype.card {e : L ↪ (Fin B × Fin A) // BadOccupancy (fun x => (e x).1)}:ℝ)/
      Fintype.card (L ↪ (Fin B × Fin A)) ≤
      (18*(A:ℝ)*Fintype.card L/(B*A))^((Fintype.card L+5)/6) := by
  let r := Fintype.card L
  let h := (r+5)/6
  have hh : 0<h := by dsimp [h,r]; omega
  have hceil : r≤6*h := by dsimp [h]; omega
  have ht := occupancy_probability_factorial (L:=L) hr3 (show Fintype.card L≤B*A by omega)
  change _≤(r.descFactorial (2*h):ℝ)/(2^h*h.factorial)*((A:ℝ)/(B*A-r+1:ℕ))^h at ht
  apply ht.trans
  calc
    _ ≤ (3*(r:ℝ)^2/(2*(h:ℝ)))^h*((A:ℝ)/(B*A-r+1:ℕ))^h :=
      mul_le_mul_of_nonneg_right (factorial_coefficient_bound r h hh) (by positivity)
    _ = ((3*(r:ℝ)^2/(2*(h:ℝ)))*((A:ℝ)/(B*A-r+1:ℕ)))^h := (mul_pow _ _ _).symm
    _ ≤ (18*(A:ℝ)*r/(B*A:ℕ))^h :=
      pow_le_pow_left₀ (by positivity) (occupancy_base_bound (B*A) r A h hr3 hr hceil) h
    _ = _ := by simp [r,h]

end Campaign.OccupancyProbability
