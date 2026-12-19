module
public import SparseScale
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

lemma ratio_as_exp {M r : ℕ} (hr : 0<r) (hM : 0<M) :
    (r:ℝ)/M=Real.exp (1-entropyScale M r) := by
  have hrp : (0:ℝ)<r := by exact_mod_cast hr
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  unfold entropyScale
  rw [show 1-(1+Real.log ((M:ℝ)/r))= -Real.log ((M:ℝ)/r) by ring,
    Real.exp_neg,Real.exp_log (div_pos hMp hrp),inv_div]

lemma sparse_half {M r : ℕ} (hr : 0<r) (hM : 0<M) (hL : 24≤entropyScale M r) : 2*r≤M := by
  have hrp : (0:ℝ)<r := by exact_mod_cast hr
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  have hl := Real.log_le_sub_one_of_pos (div_pos hMp hrp)
  have h2 : (2:ℝ)≤(M:ℝ)/r := by unfold entropyScale at hL; linarith
  have := (le_div_iff₀ hrp).mp h2
  exact_mod_cast this

lemma occupancy_base_exponential {M r l : ℕ} (hr : 0<r) (hM : 0<M)
    (hL : 24≤entropyScale M r) (hA : (3:ℝ)^l≤3*entropyScale M r) :
    18*(3:ℝ)^l*r/M≤Real.exp (-entropyScale M r/2) := by
  let L := entropyScale M r
  have hratio : (0:ℝ)≤(r:ℝ)/M := by positivity
  have hlog := log_54_scale L hL
  have hLp : 0<L := by dsimp [L]; linarith
  have he : 54*L≤Real.exp (L/2-1) := by
    rw [← Real.exp_log (by positivity : (0:ℝ)<54*L)]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    18*(3:ℝ)^l*r/M ≤ (54*L)*((r:ℝ)/M) := by
      have ht := mul_le_mul_of_nonneg_right hA hratio
      convert mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤18) using 1 <;> first | rfl | ring
    _ ≤ Real.exp (L/2-1)*((r:ℝ)/M) := mul_le_mul_of_nonneg_right he hratio
    _ = Real.exp (-L/2) := by
      rw [ratio_as_exp hr hM,←Real.exp_add]
      congr 1
      dsimp [L]
      ring

lemma occupancy_power_exponential {M r l : ℕ} (hr : 0<r) (hM : 0<M)
    (hL : 24≤entropyScale M r) (hA : (3:ℝ)^l≤3*entropyScale M r) :
    (18*(3:ℝ)^l*r/M)^((r+5)/6)≤Real.exp (-(r:ℝ)*entropyScale M r/12) := by
  have hb := occupancy_base_exponential hr hM hL hA
  have hh : (r:ℝ)≤6*((r+5)/6:ℕ) := by exact_mod_cast (show r≤6*((r+5)/6) by omega)
  calc
    _ ≤ Real.exp (-entropyScale M r/2)^((r+5)/6) := pow_le_pow_left₀ (by positivity) hb _
    _ = Real.exp (((r+5)/6:ℕ)*(-entropyScale M r/2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hLp : 0≤entropyScale M r := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hh hLp]

lemma absorb_two (x : ℝ) (hx : (blocks:ℝ)≤x) :
    2*Real.exp (-x/(2*analyticC))≤Real.exp (-x/(32*analyticC)) := by
  have he : (2:ℝ)≤Real.exp (15*x/(32*analyticC)) := by
    apply Real.exp_one_gt_two.le.trans
    apply Real.exp_le_exp.mpr
    norm_num [blocks,analyticC] at hx ⊢
    linarith
  calc
    _≤Real.exp (15*x/(32*analyticC))*Real.exp (-x/(2*analyticC)) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _=_ := by rw [←Real.exp_add]; congr 1; ring

end Campaign.GlobalHamming
