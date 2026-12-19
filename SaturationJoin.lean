module
public import SetAdmission
public import FullCubeSaturation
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
set_option maxRecDepth 2000
namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration
attribute [local instance] Classical.propDecidable

lemma family_actual_tie_bound {m d : ℕ} (W : Fin blocks → BlockSample m (Fin d))
    (hm : 0<m) (he : ¬EndpointFailure W) (x y : Fin d → F3) (hxy : x≠y) :
    mean (fun q : Fin blocks × RowIndex m=>if hammingDist (familyRow W q) x=hammingDist (familyRow W q) y then (1:ℝ) else 0)≤1/3 := by
  letI : Nonempty (Fin blocks) := ⟨⟨0,blocks_pos⟩⟩
  change mean (fun q : Fin blocks × RowIndex m=>if hammingDist (sampleRow (W q.1) q.2) x=hammingDist (sampleRow (W q.1) q.2) y then (1:ℝ) else 0)≤1/3
  rw [mean_prod]
  by_cases hr : hammingDist x y≤2
  · have hh (b : Fin blocks) := small_support_block_ties hm (W b) x y hxy hr
    simp_rw [hh]
    rw [mean_const]
  · have hr3 : 3≤hammingDist x y := by omega
    have hrd : hammingDist x y≤d := by simpa using hammingDist_le_card_fintype (x:=x) (y:=y)
    have hf : familyTie (endpointPattern x y) W≤1/3 := by
      apply le_of_not_gt
      intro h
      exact he ⟨⟨⟨hammingDist x y,by omega⟩,hr3⟩,endpointPattern x y,h⟩
    unfold familyTie at hf
    simp_rw [patternTie_actual_distance] at hf
    exact hf

lemma familySet_saturates {m d : ℕ} (W : Fin blocks → BlockSample m (Fin d))
    (hm : 0<m) (hsmall : 3^m<3*d) (he : ¬EndpointFailure W) (hc : ¬CrossCollision W) :
    Saturates (familySet W) := by
  letI : Nonempty (Fin blocks) := ⟨⟨0,blocks_pos⟩⟩
  intro x y hxy
  have ht := family_actual_tie_bound W hm he x y hxy
  have hh := finite_image_saturation (familyRow W) (familyRow_injective W hsmall hc)
    (fun w=>hammingDist w x=hammingDist w y) (by
      convert ht using 1
      apply mean_congr
      intro q
      split_ifs <;> rfl)
  have hs : Finset.univ.image (familyRow W)=familySet W := by
    ext w
    simp only [familySet,Finset.mem_image,Finset.mem_univ,true_and]
  rw [hs] at hh
  generalize hS : familySet W=S at *
  convert hh using 1
  apply congrArg (fun T : Finset (Fin d → F3)=>3*T.card)
  apply Finset.ext
  intro w
  simp only [Finset.mem_filter]

lemma full_cube_saturates (d : ℕ) : Saturates (Finset.univ : Finset (Fin d → F3)) := by
  intro x y hxy
  have ht : mean (fun w : Fin d → F3=>if hammingDist w x=hammingDist w y then (1:ℝ) else 0)≤1/3 := full_cube_ties x y hxy
  have hh := finite_image_saturation (id : (Fin d → F3) → (Fin d → F3)) Function.injective_id
    (fun w=>hammingDist w x=hammingDist w y) (by
      convert ht using 1
      apply mean_congr
      intro w
      dsimp only [id_eq]
      split_ifs <;> rfl)
  simp only [Finset.image_id] at hh
  convert hh using 1
  congr 2
  ext w
  simp only [Finset.mem_filter]

end Campaign.GlobalHamming
