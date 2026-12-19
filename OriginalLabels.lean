module
public import WithoutReplacement
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.InjectionMatching
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev Remaining {L : Type*} {h : ℕ} (mate : Fin h ↪ L) := {x : L // x ∉ Set.range mate}

/-- Internally construct the exposure ordering, from the specified mate labels.
Every other original label is retained; no random outcome enters this ordering. -/
noncomputable def labelSplit {L : Type*} [Fintype L] {h : ℕ} (mate : Fin h ↪ L) :
    (Fin (Fintype.card (Remaining mate)) ⊕ Fin h) ≃ L :=
  Equiv.ofBijective
    (Sum.elim (fun i => ((Fintype.equivFin (Remaining mate)).symm i).1) mate)
    (by
      constructor
      · intro x y he
        cases x with
        | inl i =>
          cases y with
          | inl j =>
            have hs := Subtype.ext he
            exact congrArg Sum.inl ((Fintype.equivFin (Remaining mate)).symm.injective hs)
          | inr j =>
            exact False.elim (((Fintype.equivFin (Remaining mate)).symm i).2 ⟨j,he.symm⟩)
        | inr i =>
          cases y with
          | inl j =>
            exact False.elim (((Fintype.equivFin (Remaining mate)).symm j).2 ⟨i,he⟩)
          | inr j => exact congrArg Sum.inr (mate.injective he)
      · intro x
        by_cases hx : x ∈ Set.range mate
        · obtain ⟨j,hj⟩ := hx
          exact ⟨Sum.inr j,hj⟩
        · exact ⟨Sum.inl (Fintype.equivFin (Remaining mate) ⟨x,hx⟩),by simp⟩)

@[simp] theorem labelSplit_mate {L : Type*} [Fintype L] {h : ℕ}
    (mate : Fin h ↪ L) (i : Fin h) : labelSplit mate (Sum.inr i)=mate i := rfl

noncomputable def exposedAnchor {L : Type*} [Fintype L] {h : ℕ}
    (mate : Fin h ↪ L) (anchor : Fin h → L) (hdisjoint : ∀ i j, anchor i≠mate j) :
    Fin h → Fin (Fintype.card (Remaining mate)) :=
  fun i => Fintype.equivFin (Remaining mate) ⟨anchor i,by
    rintro ⟨j,hj⟩
    exact hdisjoint i j hj.symm⟩

@[simp] theorem labelSplit_anchor {L : Type*} [Fintype L] {h : ℕ}
    (mate : Fin h ↪ L) (anchor : Fin h → L) (hdisjoint : ∀ i j, anchor i≠mate j) (i : Fin h) :
    labelSplit mate (Sum.inl (exposedAnchor mate anchor hdisjoint i))=anchor i := by
  simp [labelSplit,exposedAnchor]

theorem remaining_card {L : Type*} [Fintype L] {h : ℕ} (mate : Fin h ↪ L) :
    Fintype.card (Remaining mate)+h=Fintype.card L := by
  have hc := Fintype.card_congr (labelSplit mate)
  simpa using hc

/-- Pull back the entire injection along an actual equivalence of original labels. -/
def relabelInjection {L K S : Type*} (e : K ≃ L) : (L ↪ S) ≃ (K ↪ S) where
  toFun f := e.toEmbedding.trans f
  invFun f := e.symm.toEmbedding.trans f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

noncomputable def originalMatchingMass {L S G : Type*} [Fintype L] [Fintype S] {h : ℕ}
    (group : S → G) (mate : Fin h ↪ L) (anchor : Fin h → L) : ℝ :=
  (Fintype.card {e : L ↪ S // ∀ i, group (e (mate i))=group (e (anchor i))}:ℝ)/Fintype.card (L ↪ S)

theorem original_matching_relabel {L S G : Type*} [Fintype L] [Fintype S] {h : ℕ}
    (group : S → G) (mate : Fin h ↪ L) (anchor : Fin h → L)
    (hdisjoint : ∀ i j, anchor i≠mate j) :
    originalMatchingMass group mate anchor=
      matchingMass group (exposedAnchor mate anchor hdisjoint) := by
  let E := relabelInjection (S:=S) (labelSplit mate)
  have he (f : L ↪ S) : (∀ i, group (f (mate i))=group (f (anchor i))) ↔
      SameGroups group (exposedAnchor mate anchor hdisjoint) (E f) := by
    simp [E,relabelInjection,SameGroups]
  have hn := Fintype.card_congr (E.subtypeEquiv he)
  have hd := Fintype.card_congr E
  unfold originalMatchingMass matchingMass
  rw [hn,hd]

/-- Fixed disjoint mate/anchor labels in ANY original finite labeled family.
The exposure order is constructed above, rather than supplied as a conditional law. -/
theorem original_matching_mass_le {L S G : Type*} [Fintype L] [Fintype S] {h A : ℕ}
    (group : S → G) (mate : Fin h ↪ L) (anchor : Fin h → L)
    (hdisjoint : ∀ i j, anchor i≠mate j)
    (hfiber : ∀ g, Fintype.card {x : S // group x=g}≤A)
    (hr : Fintype.card L≤Fintype.card S) :
    originalMatchingMass group mate anchor≤((A:ℝ)/(Fintype.card S-Fintype.card L+1:ℕ))^h := by
  rw [original_matching_relabel group mate anchor hdisjoint]
  have hc := remaining_card mate
  have ht := matching_mass_le group (exposedAnchor mate anchor hdisjoint) hfiber (by omega)
  rw [hc] at ht
  exact ht

end Campaign.InjectionMatching
