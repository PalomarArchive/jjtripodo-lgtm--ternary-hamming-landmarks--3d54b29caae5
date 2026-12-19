module
public import SlotSampling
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
open Campaign.TriangularHamming Campaign.FiniteConcentration Campaign.FullTable
attribute [local instance] Classical.propDecidable

abbrev BlockSample (m : ℕ) (L : Type*) := (L ↪ Vec m) × ((L → F3) × Phases m)

noncomputable def blockBad {m : ℕ} {L : Type*} [Fintype L]
    (offset : L → F3) (negative : L → Bool) (x : BlockSample m L) : ℝ :=
  if (5/16:ℝ)<blockTie x.2.2 x.1 (fun j => offset j+x.2.1 j) negative then 1 else 0

theorem block_dense_bound {m : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (hr3 : 3≤Fintype.card L) (hr : Fintype.card L≤3^m)
    (offset : L → F3) (negative : L → Bool) :
    mean (blockBad (m:=m) offset negative)≤Real.exp (-(Fintype.card L:ℝ)/41164800) := by
  classical
  letI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty (L ↪ Vec m) := Function.Embedding.nonempty_of_card_le (by simpa [Vec,Fintype.card_pi,ZMod.card] using hr)
  rw [mean_prod]
  apply (mean_mono _ (fun _ : L ↪ Vec m => Real.exp (-(Fintype.card L:ℝ)/41164800)) ?_).trans_eq (mean_const _)
  intro e
  rw [mean_prod,mean_comm]
  apply (mean_mono _ (fun _ : Phases m => Real.exp (-(Fintype.card L:ℝ)/41164800)) ?_).trans_eq (mean_const _)
  intro g
  exact dense_column_phase_tail hr3 g e e.injective offset negative

theorem good_singleton_hierarchy_bound {l n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (hl : 0<l) (hn : 0<n) (columns : L → Vec (l+n)) (hg : ¬SingletonBad columns)
    (offset : L → F3) (negative : L → Bool) :
    mean (fun g : Phases (l+n) => if (5/16:ℝ)<blockTie g columns offset negative then 1 else 0)≤
      Real.exp (-((3:ℝ)^l*Fintype.card L)/(2*41164800)) := by
  have hs : 3≤Fintype.card (Singletons columns) := by simp only [SingletonBad,not_or,not_lt] at hg; exact hg.1
  have hs2 : (Fintype.card L:ℝ)≤2*Fintype.card (Singletons columns) := by
    exact_mod_cast (show Fintype.card L≤2*Fintype.card (Singletons columns) by simp only [SingletonBad,not_or,not_lt] at hg; exact hg.2)
  apply (hierarchy_singleton_tail hl hn columns hs offset negative).trans
  apply Real.exp_le_exp.mpr
  have hp : (0:ℝ)≤3^l := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs2 hp]

/-- Actual independent injection, column shifts and complete hierarchy sampler.
The bad-occupancy term is derived, not postulated as a conditioning event. -/
theorem block_sparse_bound {l n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (hl : 0<l) (hn : 0<n) (hr3 : 3≤Fintype.card L) (hr : 2*Fintype.card L≤3^(l+n))
    (offset : L → F3) (negative : L → Bool) :
    mean (blockBad (m:=l+n) offset negative)≤
      (18*(3:ℝ)^l*Fintype.card L/(3:ℝ)^(l+n))^((Fintype.card L+5)/6)+
      Real.exp (-((3:ℝ)^l*Fintype.card L)/(2*41164800)) := by
  classical
  letI : Nonempty (L ↪ Vec (l+n)) := Function.Embedding.nonempty_of_card_le (by simpa [Vec,Fintype.card_pi,ZMod.card] using (show Fintype.card L≤3^(l+n) by omega))
  let E := Real.exp (-((3:ℝ)^l*Fintype.card L)/(2*41164800))
  rw [mean_prod]
  have ht (e : L ↪ Vec (l+n)) : mean (fun x : (L → F3) × Phases (l+n) => blockBad offset negative (e,x))≤
      (if SingletonBad e then 1 else 0)+E := by
    rw [mean_prod]
    apply (mean_mono _ (fun _ : L → F3 => (if SingletonBad e then 1 else 0)+E) ?_).trans_eq (mean_const _)
    intro c
    by_cases hb : SingletonBad e
    · have hu : mean (fun g : Phases (l+n) => blockBad offset negative (e,c,g))≤1 := by
        apply (mean_mono _ (fun _ : Phases (l+n) => (1:ℝ)) ?_).trans_eq (mean_const _)
        intro g; unfold blockBad; split_ifs <;> norm_num
      simp only [hb,ite_true]
      exact hu.trans (by have := Real.exp_pos (-((3:ℝ)^l*Fintype.card L)/(2*41164800)); dsimp [E]; linarith)
    · simp only [hb,ite_false,zero_add]
      exact good_singleton_hierarchy_bound hl hn e hb (fun j => offset j+c j) negative
  have hu := mean_mono _ _ ht
  simp only [mean_add,mean_const] at hu
  have hv := vector_occupancy_probability hr3 hr
  dsimp [E] at hu
  linarith

end Campaign.GlobalHamming
