import ScaleConstants

namespace Campaign.GlobalHamming

theorem cubic_power_beats_quartic {d : ℕ} (hd : 50≤d) : 324*d^4<3^d := by
  induction d,hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hh : 4*(d+1)≤5*d := by omega
    have hp := Nat.pow_le_pow_left hh 4
    have hd4 : 0<d^4 := by positivity
    simp only [mul_pow] at hp
    norm_num at hp
    rw [pow_succ (3:ℕ) d]
    nlinarith

theorem collision_quarter {m d t : ℕ} (hd : 50≤d) (ht : t≤d) (hM : 3^m<3*d) :
    (t:ℝ)^2*(3*(3:ℝ)^m)^2/(3:ℝ)^d<(1/4:ℝ) := by
  have hp : (0:ℝ)<3^d := by positivity
  have htp : (t:ℝ)≤d := by exact_mod_cast ht
  have hMp : (3:ℝ)^m<3*(d:ℝ) := by exact_mod_cast hM
  have hpow : (324:ℝ)*(d:ℝ)^4<(3:ℝ)^d := by exact_mod_cast cubic_power_beats_quartic hd
  have hbound : (t:ℝ)^2*(3*(3:ℝ)^m)^2≤81*(d:ℝ)^4 := by
    calc
      _≤(d:ℝ)^2*(3*(3*(d:ℝ)))^2 := by gcongr
      _=_ := by ring
  apply (div_lt_iff₀ hp).mpr
  nlinarith

theorem dimension_minimal {d : ℕ} (hd : 1<d) :
    let m:=Nat.clog 3 d
    d≤3^m ∧ 3^m<3*d ∧ 0<m := by
  dsimp only
  have hm := Nat.clog_pos (by norm_num : 1<3) hd
  refine ⟨Nat.le_pow_clog (by norm_num) d,?_,hm⟩
  have hp := Nat.pow_pred_clog_lt_self (by norm_num : 1<3) hd
  have he : Nat.clog 3 d=(Nat.clog 3 d).pred+1 := by simp only [Nat.pred_eq_sub_one]; omega
  rw [he,pow_succ]
  omega

theorem large_dimension_bounds {d : ℕ} (hd : 3^blocks≤d) :
    50≤d ∧ blocks≤d ∧ blocks≤Nat.clog 3 d := by
  have hself : blocks≤3^blocks := by
    have ht (n : ℕ) : n≤3^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ (3:ℕ) n]
        have hp : 0<3^n := by positivity
        omega
    exact ht blocks
  have hb := blocks_ge_fifty
  refine ⟨by omega,by omega,?_⟩
  have hc := Nat.clog_mono_right 3 hd
  simpa only [Nat.clog_pow 3 blocks (by norm_num)] using hc

end Campaign.GlobalHamming
