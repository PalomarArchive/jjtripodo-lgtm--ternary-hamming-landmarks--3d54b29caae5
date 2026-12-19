module
public import CountedUnion
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.OccupancyProbability
open scoped BigOperators
open Campaign.OccupancyExtraction Campaign.InjectionMatching
attribute [local instance] Classical.propDecidable

def matchingMate {L : Type*} {h : ℕ} (p : (Fin 2 × Fin h) ↪ L) : Fin h ↪ L :=
  ⟨fun i => p (1,i),fun _ _ he => congrArg Prod.snd (p.injective he)⟩

theorem matching_disjoint {L : Type*} {h : ℕ} (p : (Fin 2 × Fin h) ↪ L) :
    ∀ i j, p (0,i)≠matchingMate p j := by
  intro i j he
  have h := congrArg Prod.fst (p.injective he)
  norm_num at h

/-- The event for each actual ordered witness is bounded by the prior exact
without-replacement theorem, with the same full sample and original labels. -/
theorem ordered_matching_probability {L : Type*} [Fintype L] {A B h : ℕ}
    (p : (Fin 2 × Fin h) ↪ L) (hr : Fintype.card L≤B*A) :
    (Fintype.card {e : L ↪ (Fin B × Fin A) // PairHolds (fun x => (e x).1) p}:ℝ)/
      Fintype.card (L ↪ (Fin B × Fin A)) ≤ ((A:ℝ)/(B*A-Fintype.card L+1:ℕ))^h := by
  have ht := uniform_partition_matching_bound (matchingMate p) (fun i => p (0,i)) (matching_disjoint p) hr
  have hc : Fintype.card {e : L ↪ (Fin B × Fin A) // PairHolds (fun x => (e x).1) p}=
      Fintype.card {e : L ↪ (Fin B × Fin A) // ∀ i, (e (matchingMate p i)).1=(e (p (0,i))).1} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun e => by simp [PairHolds,matchingMate,eq_comm])
  rw [hc,Fintype.card_embedding_eq,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact ht

/-- COMPLETE actual occupancy union with the exact 2^h h! multiplicity retained.
No extraction witness, matching count, independence, or union estimate is assumed. -/
theorem occupancy_probability_factorial {L : Type*} [Fintype L] {A B : ℕ}
    (hr3 : 3≤Fintype.card L) (hr : Fintype.card L≤B*A) :
    let h := (Fintype.card L+5)/6
    (Fintype.card {e : L ↪ (Fin B × Fin A) // BadOccupancy (fun x => (e x).1)}:ℝ)/
      Fintype.card (L ↪ (Fin B × Fin A)) ≤
      ((Fintype.card L).descFactorial (2*h):ℝ)/(2^h*h.factorial)*
        ((A:ℝ)/(B*A-Fintype.card L+1:ℕ))^h := by
  dsimp only
  let h := (Fintype.card L+5)/6
  let R := fun (e : L ↪ (Fin B × Fin A)) (p : (Fin 2 × Fin h) ↪ L) => PairHolds (fun x => (e x).1) p
  have hX : 0<Fintype.card (L ↪ (Fin B × Fin A)) := by
    simp only [Fintype.card_embedding_eq,Fintype.card_prod,Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr hr
  have hlow (e : L ↪ (Fin B × Fin A)) (he : BadOccupancy (fun x => (e x).1)) :
      2^h*h.factorial≤Fintype.card {p : (Fin 2 × Fin h) ↪ L // R e p} := by
    obtain ⟨p,hp⟩ := bad_occupancy_matching (fun x => (e x).1) hr3 he
    exact matching_multiplicity _ p hp
  have ht := multiplicity_union_bound (fun e : L ↪ (Fin B × Fin A) => BadOccupancy (fun x => (e x).1))
    R (2^h*h.factorial) (((A:ℝ)/(B*A-Fintype.card L+1:ℕ))^h) (by positivity) hX hlow
    (fun p => ordered_matching_probability p hr)
  simpa [R,h,Fintype.card_embedding_eq] using ht

end Campaign.OccupancyProbability
