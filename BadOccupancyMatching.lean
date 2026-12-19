module
public import OccupancyCounts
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

/-- This is exactly failure of s>=3 and s>=r/2, with no rounding ambiguity. -/
def BadOccupancy {L G : Type*} [Fintype L] [Fintype G] (group : L → G) : Prop :=
  singletonCount group<3 ∨ 2*singletonCount group<Fintype.card L

/-- The small cases r=3,4 are paid using the impossibility of one nonsingleton. -/
theorem bad_occupancy_nonsingletons {L G : Type*} [Fintype L] [Fintype G]
    (group : L → G) (hr : 3≤Fintype.card L) (hbad : BadOccupancy group) :
    Fintype.card L≤2*nonsingletonCount group := by
  have hp := occupancy_partition group
  have hn := nonsingleton_ne_one group
  unfold BadOccupancy at hbad
  omega

theorem bad_occupancy_pool_card {L G : Type*} [Fintype L] [Fintype G]
    (group : L → G) (hr : 3≤Fintype.card L) (hbad : BadOccupancy group) :
    (Fintype.card L+5)/6≤Fintype.card (PairPool group) := by
  have hn := bad_occupancy_nonsingletons group hr hbad
  have hp := nonsingleton_le_three_pool group
  omega

/-- COMPLETE bad-occupancy matching extraction, from the actual original fibers.
The embedding proves all 2*ceil(r/6) original labels distinct, while each pair
lies in one actual group. No matching witness or pairing premise is assumed. -/
theorem bad_occupancy_matching {L G : Type*} [Fintype L] [Fintype G]
    (group : L → G) (hr : 3≤Fintype.card L) (hbad : BadOccupancy group) :
    ∃ e : (Fin 2 × Fin ((Fintype.card L+5)/6)) ↪ L,
      ∀ i, group (e (0,i))=group (e (1,i)) :=
  exists_matching_of_pool_card group _ (bad_occupancy_pool_card group hr hbad)

/-- The same result stated directly using the count of actual singleton original labels. -/
theorem bad_original_singletons_matching {L G : Type*} [Fintype L] [Fintype G]
    (group : L → G) (hr : 3≤Fintype.card L)
    (hbad : Fintype.card {x : L // Fintype.card (Fiber group (group x))=1}<3 ∨
      2*Fintype.card {x : L // Fintype.card (Fiber group (group x))=1}<Fintype.card L) :
    ∃ e : (Fin 2 × Fin ((Fintype.card L+5)/6)) ↪ L,
      ∀ i, group (e (0,i))=group (e (1,i)) := by
  apply bad_occupancy_matching group hr
  simpa only [BadOccupancy,singletonCount_original] using hbad

/-- Operational singleton means that no distinct original label shares its group. -/
theorem singleton_fiber_iff {L G : Type*} [Fintype L] (group : L → G) (x : L) :
    Fintype.card (Fiber group (group x))=1 ↔ ∀ y, group y=group x → y=x := by
  constructor
  · intro h y hy
    have hs : Subsingleton (Fiber group (group x)) := ⟨Fintype.card_le_one_iff.mp h.le⟩
    have he : (⟨y,hy⟩ : Fiber group (group x))=⟨x,rfl⟩ := @Subsingleton.elim _ hs _ _
    exact congrArg Subtype.val he
  · intro h
    have hi : Function.Injective (fun _ : Fiber group (group x) => ()) := by
      intro a b _
      apply Subtype.ext
      exact (h a a.2).trans (h b b.2).symm
    have hle := Fintype.card_le_of_injective _ hi
    haveI : Nonempty (Fiber group (group x)) := ⟨⟨x,rfl⟩⟩
    have hp := Fintype.card_pos (α:=Fiber group (group x))
    simpa using Nat.le_antisymm (by simpa using hle) hp

end Campaign.OccupancyExtraction
