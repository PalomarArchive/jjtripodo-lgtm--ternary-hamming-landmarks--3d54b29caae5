module
public import MatchingControls
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.OccupancyExtraction
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev Fiber {L G : Type*} (group : L → G) (g : G) := {x : L // group x=g}
abbrev PairPool {L G : Type*} [Fintype L] (group : L → G) :=
  (g : G) × Fin (Fintype.card (Fiber group g)/2)

/-- Each pair consists of two consecutive positions in the actual finite group fiber. -/
def pairIndex {L G : Type*} [Fintype L] (group : L → G)
    (b : Fin 2) (p : PairPool group) : Fin (Fintype.card (Fiber group p.1)) :=
  ⟨2*p.2.val+b.val,by have hi := p.2.isLt; have hb := b.isLt; omega⟩

noncomputable def pairLabel {L G : Type*} [Fintype L] (group : L → G)
    (x : Fin 2 × PairPool group) : L :=
  ((Fintype.equivFin (Fiber group x.2.1)).symm (pairIndex group x.1 x.2)).1

theorem pairLabel_group {L G : Type*} [Fintype L] (group : L → G)
    (b : Fin 2) (p : PairPool group) : group (pairLabel group (b,p))=p.1 :=
  ((Fintype.equivFin (Fiber group p.1)).symm (pairIndex group b p)).2

/-- Pairs are internally disjoint and disjoint across different actual fibers. -/
theorem pairLabel_injective {L G : Type*} [Fintype L] (group : L → G) :
    Function.Injective (pairLabel group) := by
  rintro ⟨b,⟨g,i⟩⟩ ⟨c,⟨k,j⟩⟩ he
  have hg : g=k := (pairLabel_group group b ⟨g,i⟩).symm.trans
    ((congrArg group he).trans (pairLabel_group group c ⟨k,j⟩))
  subst k
  have hs : (Fintype.equivFin (Fiber group g)).symm (pairIndex group b ⟨g,i⟩)=
      (Fintype.equivFin (Fiber group g)).symm (pairIndex group c ⟨g,j⟩) := Subtype.ext he
  have hi := congrArg Fin.val ((Fintype.equivFin (Fiber group g)).symm.injective hs)
  change 2*i.val+b.val=2*j.val+c.val at hi
  have hb : b=c := Fin.ext (by have hb := b.isLt; have hc := c.isLt; omega)
  have hj : i=j := Fin.ext (by have hb := b.isLt; have hc := c.isLt; omega)
  subst c
  subst j
  rfl

noncomputable def pairEmbedding {L G : Type*} [Fintype L] (group : L → G) :
    (Fin 2 × PairPool group) ↪ L := ⟨pairLabel group,pairLabel_injective group⟩

/-- Select the requested number from the constructed pool, using only proved cardinality. -/
theorem exists_matching_of_pool_card {L G : Type*} [Fintype L] [Fintype G]
    (group : L → G) (h : ℕ) (hh : h≤Fintype.card (PairPool group)) :
    ∃ e : (Fin 2 × Fin h) ↪ L, ∀ i, group (e (0,i))=group (e (1,i)) := by
  obtain ⟨select⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin h)≤Fintype.card (PairPool group) by simpa using hh)
  let lift : (Fin 2 × Fin h) ↪ (Fin 2 × PairPool group) :=
    ⟨fun x => (x.1,select x.2),by
      intro x y he
      exact Prod.ext (congrArg (fun z : Fin 2 × PairPool group => z.1) he) (select.injective (congrArg (fun z : Fin 2 × PairPool group => z.2) he))⟩
  refine ⟨lift.trans (pairEmbedding group),?_⟩
  intro i
  exact (pairLabel_group group 0 (select i)).trans (pairLabel_group group 1 (select i)).symm

end Campaign.OccupancyExtraction
