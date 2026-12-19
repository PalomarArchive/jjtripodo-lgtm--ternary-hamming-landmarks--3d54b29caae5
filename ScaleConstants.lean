module
public import ActiveSampler
public import Mathlib.Data.Nat.Log
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.FiniteConcentration Campaign.TriangularHamming

def analyticC : ℕ := 41164800
def blocks : ℕ := 10560*analyticC
def badThreshold : ℕ := 320*analyticC+1
noncomputable def entropyScale (M r : ℕ) : ℝ := 1+Real.log ((M:ℝ)/r)

@[simp] theorem analyticC_value : analyticC=41164800 := rfl
theorem blocks_split : blocks=33*(320*analyticC) := by unfold blocks; ring
theorem blocks_pos : 0<blocks := by norm_num [blocks,analyticC]
theorem blocks_ge_fifty : 50≤blocks := by norm_num [blocks,analyticC]
theorem badThreshold_le : badThreshold≤blocks := by norm_num [blocks,badThreshold,analyticC]
theorem threshold_entropy : (10:ℝ)<(badThreshold:ℝ)/(32*analyticC) := by norm_num [badThreshold,analyticC]

theorem scale_ge_one {M r : ℕ} (hr : 0<r) (hMr : r≤M) : 1≤entropyScale M r := by
  have hrp : (0:ℝ)<r := by exact_mod_cast hr
  have hq : (1:ℝ)≤(M:ℝ)/r := (le_div_iff₀ hrp).mpr (by simpa using (show (r:ℝ)≤M by exact_mod_cast hMr))
  have := Real.log_nonneg hq
  unfold entropyScale
  linarith

theorem entropy_dominates_log {M r : ℕ} (hr : 0<r) (hMr : r≤M) :
    Real.log M≤(r:ℝ)*entropyScale M r := by
  have hrp : (0:ℝ)<r := by exact_mod_cast hr
  have hMp : (0:ℝ)<M := by exact_mod_cast (lt_of_lt_of_le hr hMr)
  have hl := Real.log_le_sub_one_of_pos hrp
  have hq : 0≤Real.log ((M:ℝ)/r) := Real.log_nonneg ((le_div_iff₀ hrp).mpr (by simpa using (show (r:ℝ)≤M by exact_mod_cast hMr)))
  have hrr : (1:ℝ)≤r := by exact_mod_cast hr
  rw [Real.log_div (ne_of_gt hMp) (ne_of_gt hrp)] at hq
  unfold entropyScale
  rw [Real.log_div (ne_of_gt hMp) (ne_of_gt hrp)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hrr) hq]

theorem log_three_bounds : 1<Real.log 3 ∧ Real.log 3<2 := by
  constructor
  · exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  · apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    have h := Real.add_one_le_exp (1:ℝ)
    have hp : (0:ℝ)≤Real.exp 1 := (Real.exp_pos _).le
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith

theorem logM_large {m : ℕ} (hm : blocks≤m) : (blocks:ℝ)<Real.log ((3:ℕ)^m) := by
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  have hp := log_three_bounds.1
  have hm' : (blocks:ℝ)≤m := by exact_mod_cast hm
  have hb : (0:ℝ)<blocks := by exact_mod_cast blocks_pos
  nlinarith

end Campaign.GlobalHamming
