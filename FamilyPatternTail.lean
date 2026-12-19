module
public import PatternTail
public import AverageThreshold
public import GlobalEvents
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
set_option maxHeartbeats 400000
namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration
attribute [local instance] Classical.propDecidable

noncomputable def familyTie {m d r : ℕ} (p : Pattern d r)
    (W : Fin blocks → BlockSample m (Fin d)) : ℝ := mean (fun b=>patternTie p (W b))

lemma family_pattern_probability {m d r : ℕ} (hm : blocks≤m) (hr : 3≤r) (hd : d≤3^m)
    (p : Pattern d r) :
    eventMass (fun W : Fin blocks → BlockSample m (Fin d)=>(1/3:ℝ)<familyTie p W)≤
      (2:ℝ)^blocks*Real.exp (-10*(r:ℝ)*entropyScale (3^m) r) := by
  classical
  letI : Nonempty (Fin d ↪ Vec m) := Function.Embedding.nonempty_of_card_le (by simpa [Vec,Fintype.card_pi,ZMod.card] using hd)
  let P (x : BlockSample m (Fin d)) := (5/16:ℝ)<patternTie p x
  let q := Real.exp (-(r:ℝ)*entropyScale (3^m) r/(32*analyticC))
  have hP : eventMass P≤q := by
    rw [eventMass_mean_ite]
    exact original_pattern_tail hm hr hd p
  have ht := eventMass_independent_many (I:=Fin blocks) P badThreshold q (Real.exp_pos _).le hP
  have hsub : eventMass (fun W : Fin blocks → BlockSample m (Fin d)=>(1/3:ℝ)<familyTie p W)≤
      eventMass (fun W : Fin blocks → BlockSample m (Fin d)=>badThreshold≤(Finset.univ.filter (fun i=>P (W i))).card) := by
    apply eventMass_mono
    intro W hW
    exact family_bad_threshold (fun i=>patternTie p (W i)) (fun i=>(patternTie_bounds p (W i)).2) hW
  have hrd : r≤d := by rw [←p.1.2]; exact (Finset.card_le_univ p.1.1).trans_eq (Fintype.card_fin d)
  have hL := scale_ge_one (show 0<r by omega) (hrd.trans hd)
  have hq : q^badThreshold≤Real.exp (-10*(r:ℝ)*entropyScale (3^m) r) := by
    dsimp [q]
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hx : 0≤(r:ℝ)*entropyScale (3^m) r := mul_nonneg (by positivity) (by linarith)
    have hco := threshold_entropy.le
    have hp := mul_le_mul_of_nonneg_right hco hx
    dsimp only [analyticC] at hp ⊢
    convert neg_le_neg hp using 1 <;> first | rfl | ring
  simp only [Fintype.card_fin] at ht
  exact hsub.trans (ht.trans (mul_le_mul_of_nonneg_left hq (by positivity)))

lemma fixed_size_pattern_union {m d r : ℕ} (hm : blocks≤m) (hr : 3≤r) (hrd : r≤d) (hd : d≤3^m) :
    eventMass (fun W : Fin blocks → BlockSample m (Fin d)=>∃p : Pattern d r,(1/3:ℝ)<familyTie p W)≤
      (2:ℝ)^blocks*Real.exp (-7*(r:ℝ)*entropyScale (3^m) r) := by
  classical
  have ht := eventMass_union (fun p : Pattern d r=>fun W : Fin blocks → BlockSample m (Fin d)=>(1/3:ℝ)<familyTie p W)
  have hu := Finset.sum_le_sum (fun p (_ : p∈Finset.univ)=>family_pattern_probability hm hr hd p)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
  have hc := pattern_entropy_bound (show 0<r by omega) (hrd.trans hd) hd
  have hp := mul_le_mul_of_nonneg_right hc
    (show 0≤(2:ℝ)^blocks*Real.exp (-10*(r:ℝ)*entropyScale (3^m) r) by positivity)
  have he : Real.exp (3*(r:ℝ)*entropyScale (3^m) r)*
      ((2:ℝ)^blocks*Real.exp (-10*(r:ℝ)*entropyScale (3^m) r))=
      (2:ℝ)^blocks*Real.exp (-7*(r:ℝ)*entropyScale (3^m) r) := by
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    ring
  rw [he] at hp
  exact ht.trans (hu.trans hp)

end Campaign.GlobalHamming
