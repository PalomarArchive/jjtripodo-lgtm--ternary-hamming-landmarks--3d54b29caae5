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
open Campaign.FiniteConcentration
attribute [local instance] Classical.propDecidable

lemma indicator_mean_card {I : Type*} [Fintype I] (P : I → Prop) :
    mean (fun i=>if P i then (1:ℝ) else 0)=((Finset.univ.filter P).card:ℝ)/Fintype.card I := by
  simp [mean]

lemma average_bad_count {I : Type*} [Fintype I] [Nonempty I] (Z : I → ℝ)
    (hZ : ∀i,Z i≤1) (havg : (1/3:ℝ)<mean Z) :
    Fintype.card I<33*(Finset.univ.filter (fun i=>(5/16:ℝ)<Z i)).card := by
  have hp (i : I) : Z i≤5/16+(11/16)*(if (5/16:ℝ)<Z i then (1:ℝ) else 0) := by
    split_ifs with h
    · have := hZ i; linarith
    · push Not at h; linarith
  have hm := mean_mono _ _ hp
  simp only [mean_add,mean_const_mul,mean_const,indicator_mean_card] at hm
  have hc := card_pos_real I
  have hmul := mul_le_mul_of_nonneg_right hm hc.le
  have hc0 : (Fintype.card I:ℝ)≠0 := ne_of_gt hc
  have he : (5/16+11/16*((Finset.univ.filter (fun i=>(5/16:ℝ)<Z i)).card:ℝ)/Fintype.card I)*Fintype.card I=
      5/16*Fintype.card I+11/16*(Finset.univ.filter (fun i=>(5/16:ℝ)<Z i)).card := by field_simp
  have ht : (Fintype.card I:ℝ)<33*(Finset.univ.filter (fun i=>(5/16:ℝ)<Z i)).card := by
    have hm' : mean Z*Fintype.card I≤5/16*Fintype.card I+11/16*(Finset.univ.filter (fun i=>(5/16:ℝ)<Z i)).card := by
      convert hmul using 1 <;> first | rfl | (field_simp)
    nlinarith
  exact_mod_cast ht

lemma family_bad_threshold (Z : Fin blocks → ℝ) (hZ : ∀i,Z i≤1) (havg : (1/3:ℝ)<mean Z) :
    badThreshold≤(Finset.univ.filter (fun i=>(5/16:ℝ)<Z i)).card := by
  letI : Nonempty (Fin blocks) := ⟨⟨0,blocks_pos⟩⟩
  have ht := average_bad_count Z hZ havg
  simp only [Fintype.card_fin,blocks_split] at ht
  unfold badThreshold
  omega

end Campaign.GlobalHamming
