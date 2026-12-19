module
public import ScaleConstants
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

/-- Actual discrete hierarchy scale, constructed by integer ceiling logarithm. -/
theorem power_three_scale (L : ℝ) (hL : 1<L) :
    ∃l : ℕ, 0<l ∧ L≤(3:ℝ)^l ∧ (3:ℝ)^l<3*L := by
  let l := Nat.clog 3 ⌈L⌉₊
  have hc : 1<⌈L⌉₊ := Nat.lt_ceil.mpr (by simpa using hL)
  have hl : 0<l := Nat.clog_pos (by norm_num) hc
  refine ⟨l,hl,?_,?_⟩
  · exact (Nat.le_ceil L).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1<3) ⌈L⌉₊)
  · have hp : (3:ℝ)^(l-1)<L := by
      have ht := Nat.lt_ceil.mp (Nat.pow_pred_clog_lt_self (by norm_num : 1<3) hc)
      simpa [l,Nat.pred_eq_sub_one] using ht
    have he : l=(l-1)+1 := by omega
    rw [he,pow_succ]
    nlinarith

theorem log_1296_lt_eight : Real.log 1296<8 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 4
  norm_num [Finset.sum_range_succ] at he
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/3) he 8
  rw [show (8:ℝ)=(8:ℕ)*1 by norm_num,Real.exp_nat_mul]
  norm_num at hp ⊢
  linarith

theorem log_eighteen_lt_three : Real.log 18<3 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤3) 6
  norm_num [Finset.sum_range_succ] at he
  linarith

theorem log_54_scale (L : ℝ) (hL : 24≤L) : Real.log (54*L)+1≤L/2 := by
  have hp : 0<L := by linarith
  have he : 54*L=1296*(L/24) := by ring
  rw [he,Real.log_mul (by norm_num) (ne_of_gt (div_pos hp (by norm_num)))]
  have hl := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ)<24))
  have h1296 := log_1296_lt_eight
  linarith

theorem log_le_ninth {M : ℕ} (hM : 81≤M) : Real.log M≤(M:ℝ)/9 := by
  have hMr : (81:ℝ)≤M := by exact_mod_cast hM
  have hp : (0:ℝ)<M := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ)<81))
  have h81 : Real.log 81<8 := by
    have he : (81:ℝ)=3^4 := by norm_num
    rw [he,Real.log_pow]
    have ht := log_three_bounds.2
    norm_num
    linarith
  rw [Real.log_div (ne_of_gt hp) (by norm_num)] at hl
  linarith

theorem scale_lt_logM {M r : ℕ} (hr : 3≤r) (hMr : r≤M) :
    entropyScale M r<Real.log M := by
  have hrp : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hMp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hl : Real.log 3≤Real.log r := Real.log_le_log (by norm_num) (by exact_mod_cast hr)
  unfold entropyScale
  rw [Real.log_div (ne_of_gt hMp) (ne_of_gt hrp)]
  have := log_three_bounds.1
  linarith

theorem sparse_interior_scale {m r : ℕ} (hr : 3≤r) (hrM : r≤3^m)
    (hM : 81≤3^m) (hL : 24≤entropyScale (3^m) r) :
    ∃l n : ℕ, m=l+n ∧ 0<l ∧ 0<n ∧ entropyScale (3^m) r≤(3:ℝ)^l ∧
      (3:ℝ)^l<3*entropyScale (3^m) r := by
  obtain ⟨l,hl,hlo,hhi⟩ := power_three_scale (entropyScale (3^m) r) (by linarith)
  have hlog := log_le_ninth hM
  have hscale := scale_lt_logM hr hrM
  have hlt : l<m := by
    apply (Nat.pow_lt_pow_iff_right (by norm_num : 1<3)).mp
    have hpow : (3:ℝ)^l<(3:ℝ)^m := by
      simp only [Nat.cast_pow,Nat.cast_ofNat] at hlog hscale
      nlinarith
    exact_mod_cast hpow
  refine ⟨l,m-l,by omega,hl,by omega,hlo,hhi⟩

end Campaign.GlobalHamming
