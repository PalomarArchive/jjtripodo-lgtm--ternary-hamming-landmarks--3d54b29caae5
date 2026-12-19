module
public import FiniteProbability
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
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open Campaign.FiniteConcentration

noncomputable def indicator (p : Prop) : ℝ := @ite ℝ p (Classical.propDecidable p) 1 0
noncomputable def eventMass {A : Type*} [Fintype A] (P : A → Prop) : ℝ := mean (fun a=>indicator (P a))

lemma indicator_of_true {p : Prop} (hp : p) : indicator p=1 := by simp [indicator,hp]
lemma indicator_of_false {p : Prop} (hp : ¬p) : indicator p=0 := by simp [indicator,hp]
lemma indicator_nonneg (p : Prop) : 0≤ indicator p := by unfold indicator; split_ifs <;> norm_num
lemma indicator_le_one (p : Prop) : indicator p≤1 := by unfold indicator; split_ifs <;> norm_num
lemma indicator_mono {p q : Prop} (h : p→q) : indicator p≤ indicator q := by
  by_cases hp : p
  · rw [indicator_of_true hp,indicator_of_true (h hp)]
  · rw [indicator_of_false hp]; exact indicator_nonneg q
lemma eventMass_mono {A : Type*} [Fintype A] {P Q : A → Prop} (h : ∀a,P a→Q a) : eventMass P≤eventMass Q :=
  mean_mono _ _ (fun a=>indicator_mono (h a))
lemma eventMass_nonneg {A : Type*} [Fintype A] (P : A → Prop) : 0≤eventMass P := mean_nonneg _ (fun a=>indicator_nonneg (P a))

lemma eventMass_union {I A : Type*} [Fintype I] [Fintype A] (P : I → A → Prop) :
    eventMass (fun a=>∃i,P i a)≤∑i,eventMass (P i) := by
  exact mean_exists_le_sum P

lemma eventMass_mean_ite {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    eventMass P=mean (fun a=>if P a then (1:ℝ) else 0) := by
  apply mean_congr
  intro a
  by_cases h : P a <;> simp [indicator,h]

lemma eventMass_independent_many {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (P : A → Prop) (h : ℕ) (p : ℝ) (hp : 0≤p) (hP : eventMass P≤p) :
    eventMass (fun w : I → A => h≤(Finset.univ.filter (fun i=>P (w i))).card)≤
      (2:ℝ)^Fintype.card I*p^h := by
  classical
  exact independent_many_bad_bound P h p hp hP

end Campaign.GlobalHamming
