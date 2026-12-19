module
public import GoodFamily
public import Mathlib.InformationTheory.Hamming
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
set_option maxRecDepth 4000
namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.FiniteConcentration Campaign.TriangularHamming
attribute [local instance] Classical.propDecidable

lemma finite_image_saturation {A B : Type*} [Fintype A] [Nonempty A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (P : B → Prop)
    (hmean : mean (fun a=>if P (f a) then (1:ℝ) else 0)≤1/3) :
    2*(Finset.univ.image f).card≤3*((Finset.univ.image f).filter (fun b=>¬P b)).card := by
  classical
  have hmc : mean (fun a=>if P (f a) then (1:ℝ) else 0)=
      ((Finset.univ.filter (fun a=>P (f a))).card:ℝ)/Fintype.card A := by simp [mean]
  rw [hmc] at hmean
  have hcp := card_pos_real A
  have hmul := (div_le_iff₀ hcp).mp hmean
  have hnat : 3*(Finset.univ.filter (fun a=>P (f a))).card≤Fintype.card A := by
    have hh : (3:ℝ)*(Finset.univ.filter (fun a=>P (f a))).card≤Fintype.card A := by linarith
    exact_mod_cast hh
  have hpart := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun a=>P (f a))
  have hfilter : (Finset.univ.image f).filter (fun b=>¬P b)=
      (Finset.univ.filter (fun a=>¬P (f a))).image f := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,he⟩,hb⟩; exact ⟨a,by simpa [he] using hb,he⟩
    · rintro ⟨a,ha,he⟩; exact ⟨⟨a,he⟩,by simpa [he] using ha⟩
  rw [hfilter,Finset.card_image_of_injective _ hf,Finset.card_image_of_injective _ hf,Finset.card_univ]
  simp only [Finset.card_univ] at hpart
  omega

def Saturates {d : ℕ} (S : Finset (Fin d → F3)) : Prop :=
  ∀x y : Fin d → F3,x≠y → 2*S.card≤3*(S.filter (fun w=>hammingDist w x≠hammingDist w y)).card

lemma familySet_nonempty {m d : ℕ} (W : Fin blocks → BlockSample m (Fin d)) :
    (familySet W).Nonempty := by
  letI : Nonempty (Fin blocks) := ⟨⟨0,blocks_pos⟩⟩
  exact Finset.image_nonempty.mpr Finset.univ_nonempty

end Campaign.GlobalHamming
