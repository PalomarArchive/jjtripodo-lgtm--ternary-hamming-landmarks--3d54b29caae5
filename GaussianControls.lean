module
public import HierarchyRealization
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Campaign.GaussianBudget
open scoped BigOperators
open Campaign.FiniteConcentration

/-- The exact constants used by the written smoothed tie statistic. -/
theorem gaussian_100_derivative_bounds (x : ℝ) :
    (gaussianD 100 x)^2≤100 ∧ |gaussianDD 100 x|≤200 := by
  constructor
  · exact gaussianD_sq_le 100 x (by norm_num)
  · convert abs_gaussianDD_le 100 x (by norm_num) using 1; norm_num

theorem gaussian_zero_parameter (x : ℝ) : gaussian 0 x=1 ∧ gaussianD 0 x=0 ∧ gaussianDD 0 x=0 := by
  simp [gaussian,gaussianD,gaussianDD]

theorem gaussian_range (b x : ℝ) (hb : 0≤b) : 0<gaussian b x ∧ gaussian b x≤1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    nlinarith [sq_nonneg x]

/-- A literal zero/tie indicator is bounded by the actual Gaussian, not an assumed majorant. -/
theorem tie_indicator_le_gaussian (b x : ℝ) : (if x=0 then (1:ℝ) else 0)≤gaussian b x := by
  split_ifs with h
  · subst x; simp [gaussian]
  · exact (Real.exp_pos _).le

noncomputable def tieFraction {R : Type*} [Fintype R] (z : R → ℝ) : ℝ :=
  mean (fun r => if z r=0 then 1 else 0)

theorem tieFraction_le_gaussianMean {R : Type*} [Fintype R] (b : ℝ) (z : R → ℝ) :
    tieFraction z≤gaussianMean b z := mean_mono _ _ (fun r => tie_indicator_le_gaussian b (z r))

end Campaign.GaussianBudget
