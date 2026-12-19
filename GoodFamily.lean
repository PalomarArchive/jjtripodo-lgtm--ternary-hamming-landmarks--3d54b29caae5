module
public import DistinctRows
public import EndpointUnion
public import CollisionLaw
public import CollisionArithmetic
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
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration
attribute [local instance] Classical.propDecidable

lemma eventMass_or {A : Type*} [Fintype A] (P Q : A → Prop) :
    eventMass (fun a=>P a ∨ Q a)≤eventMass P+eventMass Q := by
  unfold eventMass
  rw [←mean_add]
  apply mean_mono
  intro a
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [indicator,hp,hq]

lemma exists_outside_event {A : Type*} [Fintype A] [Nonempty A] (P : A → Prop)
    (h : eventMass P<1) : ∃a,¬P a := by
  classical
  by_contra hn
  have hall : ∀a,P a := by simpa only [not_exists,not_not] using hn
  have he : eventMass P=1 := by unfold eventMass; simp only [indicator_of_true (hall _),mean_const]
  linarith

theorem exists_good_family {m d : ℕ} (hm : blocks≤m) (hd : d≤3^m)
    (hsmall : 3^m<3*d) (hlarge : 50≤d) (ht : blocks≤d) :
    ∃W : Fin blocks → BlockSample m (Fin d),¬EndpointFailure W ∧ ¬CrossCollision W := by
  letI : Nonempty (Fin d ↪ Vec m) := Function.Embedding.nonempty_of_card_le (by simpa [Vec,Fintype.card_pi,ZMod.card] using hd)
  have he := endpoint_failure_bound hm hd
  have hc := (cross_collision_union (t:=blocks) hd).trans_lt (collision_quarter hlarge ht hsmall)
  have hu := eventMass_or (fun W : Fin blocks → BlockSample m (Fin d)=>EndpointFailure W) CrossCollision
  have hb : eventMass (fun W : Fin blocks → BlockSample m (Fin d)=>EndpointFailure W ∨ CrossCollision W)<1 := by linarith
  obtain ⟨W,hW⟩ := exists_outside_event _ hb
  exact ⟨W,fun h=>hW (Or.inl h),fun h=>hW (Or.inr h)⟩

theorem exists_good_family_large_dimension {d : ℕ} (hd : 3^blocks≤d) :
    ∃W : Fin blocks → BlockSample (Nat.clog 3 d) (Fin d),¬EndpointFailure W ∧ ¬CrossCollision W := by
  obtain ⟨h50,ht,hm⟩ := large_dimension_bounds hd
  obtain ⟨hM,hsmall,_⟩ := dimension_minimal (show 1<d by omega)
  exact exists_good_family hm hM hsmall h50 ht

def familyRow {m d : ℕ} (W : Fin blocks → BlockSample m (Fin d))
    (q : Fin blocks × RowIndex m) : Fin d → F3 := sampleRow (W q.1) q.2

theorem familyRow_injective {m d : ℕ} (W : Fin blocks → BlockSample m (Fin d))
    (hsmall : 3^m<3*d) (hc : ¬CrossCollision W) : Function.Injective (familyRow W) := by
  intro q q' he
  by_cases hi : q.1=q'.1
  · apply Prod.ext hi
    have hb := physicalRow_injective (W q.1).2.2 (W q.1).1 (W q.1).1.injective (W q.1).2.1
      (show 3^m/3<d by omega)
    apply hb
    simpa only [familyRow,sampleRow,hi] using he
  · exact False.elim (hc ⟨q.1,q'.1,hi,q.2,q'.2,he⟩)

noncomputable def familySet {m d : ℕ} (W : Fin blocks → BlockSample m (Fin d)) : Finset (Fin d → F3) :=
  Finset.univ.image (familyRow W)

theorem familySet_card {m d : ℕ} (W : Fin blocks → BlockSample m (Fin d))
    (hsmall : 3^m<3*d) (hc : ¬CrossCollision W) :
    (familySet W).card=3*blocks*3^m := by
  rw [familySet,Finset.card_image_of_injective _ (familyRow_injective W hsmall hc),Finset.card_univ,Fintype.card_prod,Fintype.card_fin,row_index_card]
  ring

end Campaign.GlobalHamming
