module
public import FamilyPatternTail
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

set_option synthInstance.maxSize 512
namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration
attribute [local instance] Classical.propDecidable

abbrev LargeSizes (d : ℕ) := {r : Fin (d+1) // 3≤r.1}
def EndpointFailure {m d : ℕ} (W : Fin blocks → BlockSample m (Fin d)) : Prop :=
  ∃r : LargeSizes d,∃p : Pattern d r.1.1,(1/3:ℝ)<familyTie p W

lemma endpoint_failure_bound {m d : ℕ} (hm : blocks≤m) (hd : d≤3^m) :
    eventMass (fun W : Fin blocks → BlockSample m (Fin d)=>EndpointFailure W)<(1/4:ℝ) := by
  classical
  let M : ℝ := (3:ℝ)^m
  have hm1 : 1≤m := by have := blocks_pos; omega
  have hM3 : (3:ℝ)≤M := by
    dsimp [M]
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) hm1
  have hMp : 0<M := by linarith
  have hlog (r : LargeSizes d) : Real.log M≤(r.1.1:ℝ)*entropyScale (3^m) r.1.1 := by
    have ht := entropy_dominates_log (show 0<r.1.1 by have := r.2; omega)
      (show r.1.1≤3^m by have := r.1.2; omega)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ht
  have hsum := eventMass_union (fun r : LargeSizes d=>fun W : Fin blocks → BlockSample m (Fin d)=>∃p : Pattern d r.1.1,(1/3:ℝ)<familyTie p W)
  have hp (r : LargeSizes d) : eventMass (fun W : Fin blocks → BlockSample m (Fin d)=>∃p : Pattern d r.1.1,(1/3:ℝ)<familyTie p W)≤
      (2:ℝ)^blocks*Real.exp (-7*Real.log M) := by
    apply (fixed_size_pattern_union hm r.2 (by have := r.1.2; omega) hd).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have := hlog r
    linarith
  have hu := Finset.sum_le_sum (fun r (_ : r∈Finset.univ)=>hp r)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
  have hcard : (Fintype.card (LargeSizes d):ℝ)≤2*M := by
    have hc := Fintype.card_subtype_le (fun r : Fin (d+1)=>3≤r.1)
    simp only [Fintype.card_fin] at hc
    have hdR : (d:ℝ)≤M := by dsimp [M]; exact_mod_cast hd
    have hcc : (Fintype.card (LargeSizes d):ℝ)≤d+1 := by exact_mod_cast hc
    linarith
  have htwo : (2:ℝ)^blocks≤M := by
    calc
      _≤(3:ℝ)^blocks := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _≤M := pow_le_pow_right₀ (by norm_num) hm
  have hcoef : (Fintype.card (LargeSizes d):ℝ)*((2:ℝ)^blocks*Real.exp (-7*Real.log M))≤
      2*M^2*Real.exp (-7*Real.log M) := by
    calc
      _≤(2*M)*(M*Real.exp (-7*Real.log M)) := by gcongr
      _=_ := by ring
  have hexp : Real.exp (-7*Real.log M)=1/M^7 := by
    rw [show -7*Real.log M= -((7:ℕ)*Real.log M) by norm_num,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log hMp]
    simp only [one_div]
  have hlast : 2*M^2*Real.exp (-7*Real.log M)<(1/4:ℝ) := by
    rw [hexp]
    have h5 : (3:ℝ)^5≤M^5 := pow_le_pow_left₀ (by norm_num) hM3 5
    have he : 2*M^2*(1/M^7)=2/M^5 := by field_simp
    rw [he]
    apply (div_lt_iff₀ (pow_pos hMp _)).mpr
    norm_num at h5
    linarith
  exact (hsum.trans (hu.trans hcoef)).trans_lt hlast

end Campaign.GlobalHamming
