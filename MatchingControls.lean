module
public import UniformPartition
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

/-- A genuine two-label sample without replacement has 12, not 16, outcomes. -/
theorem two_label_sample_card : Fintype.card (Fin 2 ↪ (Fin 2 × Fin 2))=12 := by
  norm_num [Fintype.card_embedding_eq,Nat.descFactorial]

/-- Four of those twelve injections share the actual first-coordinate group. -/
theorem two_label_same_group_card :
    (Finset.univ.filter (fun f : Fin 2 → Fin 2 × Fin 2 => f 0≠f 1 ∧ (f 0).1=(f 1).1)).card=4 := by decide

/-- With only one slot per group, distinct original labels can never share a group. -/
theorem singleton_groups_forbid_pair {L G : Type*} (e : L ↪ (G × Fin 1))
    (a b : L) (hab : a≠b) : (e a).1≠(e b).1 := by
  intro hg
  apply hab
  apply e.injective
  exact Prod.ext hg (Subsingleton.elim _ _)

/-- Zero requested pairs has probability one when the injection sample is nonempty. -/
theorem zero_pairs_mass {S G : Type*} [Fintype S] {q : ℕ} (group : S → G)
    (anchor : Fin 0 → Fin q) (hq : q≤Fintype.card S) : matchingMass group anchor=1 := by
  classical
  have hp : (0:ℝ)<(Fintype.card S).descFactorial q := by
    exact_mod_cast Nat.descFactorial_pos.mpr hq
  have he : ∀ e : (Fin q ⊕ Fin 0) ↪ S, SameGroups group anchor e := by
    intro e i
    exact Fin.elim0 i
  simp [matchingMass,he,Fintype.card_embedding_eq,ne_of_gt hp]

end Campaign.InjectionMatching
