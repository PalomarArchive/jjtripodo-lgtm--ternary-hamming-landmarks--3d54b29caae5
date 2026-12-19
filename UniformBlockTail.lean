module
public import SparseArithmetic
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
open Campaign.TriangularHamming Campaign.FiniteConcentration

/-- The complete one-block law on ONE actual sampler, uniformly over all support sizes.
The hierarchy scale and occupancy law are constructed in the source closure. -/
theorem uniform_block_tail {m : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (hm : blocks≤m) (hr3 : 3≤Fintype.card L) (hr : Fintype.card L≤3^m)
    (offset : L → F3) (negative : L → Bool) :
    mean (blockBad (m:=m) offset negative)≤
      Real.exp (-(Fintype.card L:ℝ)*entropyScale (3^m) (Fintype.card L)/(32*analyticC)) := by
  let r := Fintype.card L
  have hrp : 0<r := by dsimp [r]; omega
  have hMp : 0<(3:ℕ)^m := by positivity
  have hL1 := scale_ge_one hrp hr
  by_cases hL : 24≤entropyScale (3^m) r
  · have hM81 : 81≤(3:ℕ)^m := by
      have hm4 : 4≤m := by have := blocks_ge_fifty; omega
      calc
        81=(3:ℕ)^4 := by norm_num
        _≤3^m := Nat.pow_le_pow_right (by norm_num) hm4
    obtain ⟨l,n,hmn,hl,hn,hlo,hhi⟩ := sparse_interior_scale hr3 hr hM81 hL
    subst m
    have hhalf := sparse_half hrp hMp hL
    have ht := block_sparse_bound hl hn hr3 hhalf offset negative
    have ho := occupancy_power_exponential hrp hMp hL hhi.le
    have hexp1 : Real.exp (-(r:ℝ)*entropyScale (3^(l+n)) r/12)≤
        Real.exp (-(r:ℝ)*entropyScale (3^(l+n)) r/(2*analyticC)) := by
      apply Real.exp_le_exp.mpr
      have hx : 0≤(r:ℝ)*entropyScale (3^(l+n)) r := mul_nonneg (by positivity) (by linarith)
      norm_num [analyticC]
      linarith
    have hexp2 : Real.exp (-((3:ℝ)^l*r)/(2*41164800))≤
        Real.exp (-(r:ℝ)*entropyScale (3^(l+n)) r/(2*analyticC)) := by
      apply Real.exp_le_exp.mpr
      have hp := mul_le_mul_of_nonneg_left hlo (show (0:ℝ)≤r by positivity)
      norm_num [analyticC]
      nlinarith
    have hx : (blocks:ℝ)≤(r:ℝ)*entropyScale (3^(l+n)) r := by
      have hh : (blocks:ℝ)<Real.log ((3^(l+n):ℕ):ℝ) := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using logM_large hm
      exact hh.le.trans (entropy_dominates_log hrp hr)
    have hab := absorb_two ((r:ℝ)*entropyScale (3^(l+n)) r) hx
    have := ho.trans hexp1
    dsimp [r] at ht ho hexp1 hexp2 hab this
    simp only [Nat.cast_pow,Nat.cast_ofNat,analyticC,neg_mul] at ht ho hexp1 hexp2 hab this ⊢
    have hsum : mean (blockBad (m:=l+n) offset negative)≤
        2*Real.exp (-((Fintype.card L:ℝ)*entropyScale (3^(l+n)) (Fintype.card L))/(2*41164800)) := by linarith
    exact hsum.trans hab
  · have ht := block_dense_bound hr3 hr offset negative
    apply ht.trans
    apply Real.exp_le_exp.mpr
    have hr0 : (0:ℝ)≤Fintype.card L := by positivity
    norm_num [analyticC]
    dsimp [r] at hL
    push Not at hL
    nlinarith [mul_le_mul_of_nonneg_left hL.le hr0]

end Campaign.GlobalHamming
