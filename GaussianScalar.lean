module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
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

namespace Campaign.GaussianBudget

noncomputable def gaussian (b x : ℝ) : ℝ := Real.exp (-b*x^2)
noncomputable def gaussianD (b x : ℝ) : ℝ := -2*b*x*Real.exp (-b*x^2)
noncomputable def gaussianDD (b x : ℝ) : ℝ := (4*b^2*x^2-2*b)*Real.exp (-b*x^2)

theorem hasDerivAt_gaussian (b x : ℝ) : HasDerivAt (gaussian b) (gaussianD b x) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (-b)).exp
  convert h using 1 <;> first | rfl | (dsimp [gaussianD]; ring)

theorem hasDerivAt_gaussianD (b x : ℝ) : HasDerivAt (gaussianD b) (gaussianDD b x) x := by
  have h := ((hasDerivAt_id x).const_mul (-2*b)).mul (hasDerivAt_gaussian b x)
  convert h using 1 <;> first | rfl | (dsimp [gaussian,gaussianD,gaussianDD]; ring)

theorem exp_mul_neg (t : ℝ) : Real.exp t*Real.exp (-t)=1 := by rw [← Real.exp_add]; simp

theorem four_mul_le_exp_two (t : ℝ) (ht : 0≤t) : 4*t≤Real.exp (2*t) := by
  have he := Real.add_one_le_exp t
  have hs := mul_self_le_mul_self (by linarith : 0≤t+1) he
  have hp : Real.exp t*Real.exp t=Real.exp (2*t) := by rw [← Real.exp_add]; congr 1; ring
  rw [hp] at hs
  nlinarith [sq_nonneg (t-1)]

theorem two_mul_sub_one_abs (t : ℝ) (ht : 0≤t) : |2*t-1|≤Real.exp t := by
  have he := Real.add_one_le_exp (t/2)
  have hs := mul_self_le_mul_self (by linarith : 0≤t/2+1) he
  have hp : Real.exp (t/2)*Real.exp (t/2)=Real.exp t := by rw [← Real.exp_add]; congr 1; ring
  rw [hp] at hs
  have he0 := Real.one_le_exp ht
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (t-2)]

/-- Exact global first-derivative energy bound, derived from the Gaussian formula. -/
theorem gaussianD_sq_le (b x : ℝ) (hb : 0≤b) : (gaussianD b x)^2≤b := by
  let t := b*x^2
  have ht : 0≤t := mul_nonneg hb (sq_nonneg x)
  have he := mul_le_mul_of_nonneg_right (four_mul_le_exp_two t ht) (Real.exp_pos (-(2*t))).le
  rw [exp_mul_neg] at he
  have hh : (gaussianD b x)^2=b*(4*t*Real.exp (-(2*t))) := by
    dsimp [gaussianD,t]
    rw [mul_pow,mul_pow,mul_pow,← Real.exp_nat_mul]
    ring_nf
  rw [hh]
  nlinarith [mul_le_mul_of_nonneg_left he hb]

/-- Exact global second-derivative bound, not an assumed smoothness certificate. -/
theorem abs_gaussianDD_le (b x : ℝ) (hb : 0≤b) : |gaussianDD b x|≤2*b := by
  let t := b*x^2
  have ht : 0≤t := mul_nonneg hb (sq_nonneg x)
  have he := mul_le_mul_of_nonneg_right (two_mul_sub_one_abs t ht) (Real.exp_pos (-t)).le
  rw [exp_mul_neg] at he
  have hh : |gaussianDD b x|=(2*b)*(|2*t-1| *Real.exp (-t)) := by
    have h : gaussianDD b x=(2*b)*(2*t-1)*Real.exp (-t) := by dsimp [gaussianDD,t]; ring
    rw [h,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤2*b),abs_of_pos (Real.exp_pos _)]
    ring
  rw [hh]
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0≤2*b)]

end Campaign.GaussianBudget
