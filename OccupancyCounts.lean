module
public import FiberPairing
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

noncomputable def singletonCount {L G : Type*} [Fintype L] [Fintype G] (group : L → G) : ℕ :=
  ∑ g, if Fintype.card (Fiber group g)=1 then 1 else 0

noncomputable def nonsingletonCount {L G : Type*} [Fintype L] [Fintype G] (group : L → G) : ℕ :=
  ∑ g, if Fintype.card (Fiber group g)=1 then 0 else Fintype.card (Fiber group g)

theorem fiber_total {L G : Type*} [Fintype L] [Fintype G] (group : L → G) :
    (∑ g, Fintype.card (Fiber group g))=Fintype.card L := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv group)
  simpa [Fintype.card_sigma,Fiber] using h

theorem pool_card {L G : Type*} [Fintype L] [Fintype G] (group : L → G) :
    Fintype.card (PairPool group)=∑ g, Fintype.card (Fiber group g)/2 := by simp [PairPool]

/-- The count really is the number of original labels in singleton fibers. -/
theorem singletonCount_original {L G : Type*} [Fintype L] [Fintype G] (group : L → G) :
    singletonCount group=Fintype.card {x : L // Fintype.card (Fiber group (group x))=1} := by
  classical
  have hsum : (∑ x : L, if Fintype.card (Fiber group (group x))=1 then 1 else 0)=
      ∑ g : G, ∑ x : Fiber group g, if Fintype.card (Fiber group g)=1 then 1 else 0 := by
    rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv group)]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro x _
    simp [Equiv.sigmaFiberEquiv,x.2]
  have he (g : G) : (∑ _x : Fiber group g, if Fintype.card (Fiber group g)=1 then 1 else 0)=
      if Fintype.card (Fiber group g)=1 then 1 else 0 := by
    by_cases h : Fintype.card (Fiber group g)=1 <;> simp [h]
  simp_rw [he] at hsum
  unfold singletonCount
  rw [← hsum]
  simp [Fintype.card_subtype]

theorem occupancy_partition {L G : Type*} [Fintype L] [Fintype G] (group : L → G) :
    singletonCount group+nonsingletonCount group=Fintype.card L := by
  unfold singletonCount nonsingletonCount
  rw [← Finset.sum_add_distrib]
  convert fiber_total group using 1
  apply Finset.sum_congr rfl
  intro g _
  split_ifs with h <;> simp [h]

theorem nonsingleton_le_three_pool {L G : Type*} [Fintype L] [Fintype G] (group : L → G) :
    nonsingletonCount group≤3*Fintype.card (PairPool group) := by
  rw [pool_card,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  change (if Fintype.card (Fiber group g)=1 then 0 else Fintype.card (Fiber group g))≤_
  split_ifs with h <;> omega

/-- Exactly one nonsingleton original label is impossible in any finite partition. -/
theorem nonsingleton_ne_one {L G : Type*} [Fintype L] [Fintype G] (group : L → G) :
    nonsingletonCount group≠1 := by
  intro h
  have hpos : 0<∑ g, if Fintype.card (Fiber group g)=1 then 0 else Fintype.card (Fiber group g) := by
    change 0<nonsingletonCount group
    omega
  obtain ⟨g,_,hg⟩ := Finset.sum_pos_iff.mp hpos
  have hle : (if Fintype.card (Fiber group g)=1 then 0 else Fintype.card (Fiber group g))≤nonsingletonCount group := by
    unfold nonsingletonCount
    exact Finset.single_le_sum (f:=fun g => if Fintype.card (Fiber group g)=1 then 0 else Fintype.card (Fiber group g)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  split_ifs at hg hle <;> omega

end Campaign.OccupancyExtraction
