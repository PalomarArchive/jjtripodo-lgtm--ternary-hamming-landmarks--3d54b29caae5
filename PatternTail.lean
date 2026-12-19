module
public import UniformBlockTail
public import PatternCounting
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

set_option maxHeartbeats 400000
set_option maxRecDepth 10000
namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration
attribute [local instance] Classical.propDecidable

noncomputable def patternTie {m d r : ℕ} (p : Pattern d r) (x : BlockSample m (Fin d)) : ℝ :=
  let A := {j : Fin d // j∈p.1.1}
  let y := restrictSample (fun j : Fin d=>j∈p.1.1) x
  @blockTie m A (Fintype.ofFinite A) y.2.2 y.1 (fun j=>(p.2 j).2+y.2.1 j) (fun j=>(p.2 j).1)

lemma mean_fintype_irrel {A : Type*} (I J : Fintype A) (f : A → ℝ) :
    @mean A I f=@mean A J f := by
  exact congrArg (fun K : Fintype A=>@mean A K f) (Subsingleton.elim I J)

lemma patternTie_bounds {m d r : ℕ} (p : Pattern d r) (x : BlockSample m (Fin d)) :
    0≤patternTie p x ∧ patternTie p x≤1 := by
  constructor
  · exact mean_nonneg _ (fun _=>by split_ifs <;> norm_num)
  · apply (mean_mono _ (fun _ : RowIndex m => (1:ℝ)) (fun _=>by split_ifs <;> norm_num)).trans_eq
    exact mean_const _

/-- Every original support-pattern has the bound under the SAME full d-column sample. -/
theorem original_pattern_tail {m d r : ℕ} (hm : blocks≤m) (hr : 3≤r) (hd : d≤3^m)
    (p : Pattern d r) :
    mean (fun x : BlockSample m (Fin d) => if (5/16:ℝ)<patternTie p x then 1 else 0)≤
      Real.exp (-(r:ℝ)*entropyScale (3^m) r/(32*analyticC)) := by
  classical
  let A := {j : Fin d // j∈p.1.1}
  letI : Fintype A := Fintype.ofFinite A
  have hcard : Fintype.card A=r := by
    have hh : Fintype.card A=p.1.1.card := by
      convert Fintype.card_coe p.1.1 using 1
    exact hh.trans p.1.2
  have hrd : r≤d := by rw [←p.1.2]; exact (Finset.card_le_univ p.1.1).trans_eq (Fintype.card_fin d)
  let F : BlockSample m A → ℝ := @blockBad m A (Fintype.ofFinite A) (fun j=>(p.2 j).2) (fun j=>(p.2 j).1)
  have hh := active_sampler_mean (m:=m) (fun j : Fin d=>j∈p.1.1) (by simpa using hd) F
  have ht := @uniform_block_tail m A (Fintype.ofFinite A) (Classical.decEq A) hm
    (by omega) (by omega) (fun j=>(p.2 j).2) (fun j=>(p.2 j).1)
  rw [hcard] at ht
  have hF : (fun x : BlockSample m (Fin d) => if (5/16:ℝ)<patternTie p x then (1:ℝ) else 0)=
      (fun x=>F (restrictSample (fun j : Fin d=>j∈p.1.1) x)) := by
    funext x
    unfold F patternTie blockBad
    split_ifs <;> rfl
  rw [hF]
  apply le_of_eq_of_le ?_ ht
  exact (mean_fintype_irrel _ _ (fun x=>F (restrictSample (fun j : Fin d=>j∈p.1.1) x))).trans
    (hh.trans (mean_fintype_irrel _ _ F))

lemma pattern_entropy_bound {d r M : ℕ} (hr : 0<r) (hrM : r≤M) (hd : d≤M) :
    (Fintype.card (Pattern d r):ℝ)≤Real.exp (3*(r:ℝ)*entropyScale M r) := by
  have hrp : (0:ℝ)<r := by exact_mod_cast hr
  have hMp : (0:ℝ)<M := by exact_mod_cast (lt_of_lt_of_le hr hrM)
  have hL := scale_ge_one hr hrM
  have hb : 18*(M:ℝ)/r≤Real.exp (3*entropyScale M r) := by
    rw [←Real.exp_log (by positivity : (0:ℝ)<18*(M:ℝ)/r)]
    apply Real.exp_le_exp.mpr
    rw [show 18*(M:ℝ)/r=18*((M:ℝ)/r) by ring,Real.log_mul (by norm_num) (ne_of_gt (div_pos hMp hrp))]
    have h18 := log_eighteen_lt_three
    unfold entropyScale at hL ⊢
    linarith
  calc
    _≤(18*(M:ℝ)/r)^r := pattern_entropy_base hr hd
    _≤Real.exp (3*entropyScale M r)^r := pow_le_pow_left₀ (by positivity) hb r
    _=_ := by rw [←Real.exp_nat_mul]; congr 1; ring

end Campaign.GlobalHamming
