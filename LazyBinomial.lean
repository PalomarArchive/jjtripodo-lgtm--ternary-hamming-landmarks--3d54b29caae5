module
public import Kernels
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Campaign.TernaryAtom

/-- Actual lazy-walk convolution is identified with a binomial coefficient at every nonnegative site. -/
theorem qIter_binomial (n k : ℕ) :
    qIter n delta k = ((2*n).choose (n+k) : ℝ)/(4:ℝ)^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [qIter,delta]
            all_goals omega
  | succ n ih =>
    cases k with
    | zero =>
      have hs := (qIter_symmetricUnimodal n delta_symmetricUnimodal).1 1
      have hc : (2*(n+1)).choose (n+1) = 2*((2*n).choose n+(2*n).choose (n+1)) := by
        have ho : (2*n+1).choose n=(2*n+1).choose (n+1) := by
          have h := Nat.choose_symm (show n≤2*n+1 by omega)
          simpa only [show 2*n+1-n=n+1 by omega] using h.symm
        rw [show 2*(n+1)=2*n+1+1 by omega,Nat.choose_succ_succ',ho,Nat.choose_succ_succ']
        omega
      change (qIter n delta (0-1)+2*qIter n delta 0+qIter n delta (0+1))/4 = _
      norm_num only [zero_sub,zero_add,Nat.add_zero]
      have hi0 : qIter n delta 0=((2*n).choose n : ℝ)/(4:ℝ)^n := by simpa using ih 0
      have hi1 : qIter n delta 1=((2*n).choose (n+1) : ℝ)/(4:ℝ)^n := by simpa using ih 1
      rw [hs,hi0,hi1,hc,pow_succ]
      push_cast
      ring
    | succ k =>
      have hc : (2*(n+1)).choose ((n+1)+(k+1)) =
          (2*n).choose (n+k)+2*(2*n).choose (n+k+1)+(2*n).choose (n+k+2) := by
        rw [show 2*(n+1)=2*n+1+1 by omega,show (n+1)+(k+1)=n+k+1+1 by omega,
          Nat.choose_succ_succ',Nat.choose_succ_succ',Nat.choose_succ_succ',show n+k+1+1=n+k+2 by omega]
        omega
      change (qIter n delta (((k+1:ℕ):ℤ)-1)+2*qIter n delta ((k+1:ℕ):ℤ)+
        qIter n delta (((k+1:ℕ):ℤ)+1))/4 = _
      rw [show (((k+1:ℕ):ℤ)-1)=(k:ℤ) by omega,show (((k+1:ℕ):ℤ)+1)=((k+2:ℕ):ℤ) by omega,
        ih k,ih (k+1),ih (k+2),hc,pow_succ]
      push_cast
      ring

noncomputable def centralProb (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ)/(4:ℝ)^n

theorem lazy_center (n : ℕ) : qIter n delta 0=centralProb n := by
  simpa [centralProb,Nat.centralBinom] using qIter_binomial n 0

theorem centralProb_nonneg (n : ℕ) : 0≤centralProb n := by unfold centralProb; positivity

theorem centralProb_ratio (n : ℕ) :
    centralProb (n+1)=((2*(n:ℝ)+1)/(2*((n:ℝ)+1)))*centralProb n := by
  have h : ((n:ℝ)+1)*(Nat.centralBinom (n+1) : ℝ)=2*(2*(n:ℝ)+1)*(Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold centralProb
  rw [pow_succ]
  have hn : (n:ℝ)+1≠0 := by positivity
  have hp : (4:ℝ)^n≠0 := by positivity
  field_simp
  nlinarith

theorem centralProb_square (n : ℕ) : (centralProb n)^2≤1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [centralProb]
  | succ n ih =>
    rw [centralProb_ratio,mul_pow]
    have hr : ((2*(n:ℝ)+1)/(2*((n:ℝ)+1)))^2≤((n:ℝ)+1)/((n:ℝ)+2) := by
      rw [div_pow]
      apply (div_le_div_iff₀ (by positivity : (0:ℝ)<(2*((n:ℝ)+1))^2) (by positivity : (0:ℝ)<(n:ℝ)+2)).mpr
      nlinarith [show (0:ℝ)≤n by positivity]
    have h1 := mul_le_mul_of_nonneg_right hr (sq_nonneg (centralProb n))
    have h2 := mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ)≤((n:ℝ)+1)/((n:ℝ)+2))
    have he : (((n:ℝ)+1)/((n:ℝ)+2))*(1/((n:ℝ)+1))=1/((n:ℝ)+2) := by field_simp
    rw [he] at h2
    convert h1.trans h2 using 1 <;> first | rfl | norm_num [Nat.cast_add,add_assoc]

/-- The classical product-ratio bound, with no asymptotic estimate assumed. -/
theorem centralProb_le_inv_sqrt (n : ℕ) : centralProb n≤1/Real.sqrt ((n:ℝ)+1) := by
  have hn : 0<(n:ℝ)+1 := by positivity
  have hs := Real.sq_sqrt hn.le
  have hb := (mul_le_mul_of_nonneg_right (centralProb_square n) hn.le)
  have he : (1/((n:ℝ)+1))*((n:ℝ)+1)=1 := by field_simp
  rw [he] at hb
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hn)).mpr
  have hp : 0≤centralProb n*Real.sqrt ((n:ℝ)+1) := mul_nonneg (centralProb_nonneg n) (Real.sqrt_nonneg _)
  have hsq : (centralProb n*Real.sqrt ((n:ℝ)+1))^2≤1 := by
    rw [mul_pow,hs]
    exact hb
  nlinarith

theorem ternary_operator_atom_bound (n : ℕ) (k : ℤ) :
    pIter n delta k≤1/Real.sqrt ((n:ℝ)+1) := by
  exact (ternary_atom_le_lazy_center n k).trans ((lazy_center n).trans_le (centralProb_le_inv_sqrt n))

end Campaign.TernaryAtom
