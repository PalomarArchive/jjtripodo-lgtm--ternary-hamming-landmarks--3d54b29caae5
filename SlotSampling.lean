module
public import DenseColumnPhases
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration Campaign.FullTable Campaign.OccupancyExtraction Campaign.OccupancyProbability
attribute [local instance] Classical.propDecidable

def splitVecEquiv (l n : ℕ) : Vec (l+n) ≃ Vec n × Vec l where
  toFun v := (tail v,head v)
  invFun x := Fin.append x.2 x.1
  left_inv v := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [head]
    · intro j; simp [tail]
  right_inv x := by
    apply Prod.ext
    · funext i; simp [tail]
    · funext i; simp [head]

noncomputable def slotEquiv (l n : ℕ) : Vec (l+n) ≃
    Fin (Fintype.card (Vec n)) × Fin (Fintype.card (Vec l)) :=
  (splitVecEquiv l n).trans (Equiv.prodCongr (Fintype.equivFin (Vec n)) (Fintype.equivFin (Vec l)))

def codomainInjectionEquiv {L S T : Type*} (E : S ≃ T) : (L ↪ S) ≃ (L ↪ T) where
  toFun e := e.trans E.toEmbedding
  invFun e := e.trans E.symm.toEmbedding
  left_inv e := by ext x; simp
  right_inv e := by ext x; simp

@[simp] theorem slot_first_eq_iff {l n : ℕ} (v w : Vec (l+n)) :
    (slotEquiv l n v).1=(slotEquiv l n w).1 ↔ tail v=tail w := by
  exact (Fintype.equivFin (Vec n)).injective.eq_iff

theorem slot_singleton_count {l n : ℕ} {L : Type*} [Fintype L] (columns : L → Vec (l+n)) :
    singletonCount (fun j => (slotEquiv l n (columns j)).1)=Fintype.card (Singletons columns) := by
  rw [singletonCount_original]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro j
  rw [singleton_fiber_iff]
  simp only [slot_first_eq_iff,IsSingletonSuffix]

def SingletonBad {l n : ℕ} {L : Type*} [Fintype L] (columns : L → Vec (l+n)) : Prop :=
  Fintype.card (Singletons columns)<3 ∨ 2*Fintype.card (Singletons columns)<Fintype.card L

theorem singletonBad_slots {l n : ℕ} {L : Type*} [Fintype L] (columns : L → Vec (l+n)) :
    SingletonBad columns ↔ BadOccupancy (fun j => (slotEquiv l n (columns j)).1) := by
  simp only [SingletonBad,BadOccupancy,slot_singleton_count]

/-- Exact occupancy law on the ACTUAL vector slots, via a proved grouping bijection. -/
theorem vector_occupancy_probability {l n : ℕ} {L : Type*} [Fintype L]
    (hr3 : 3≤Fintype.card L) (hr : 2*Fintype.card L≤3^(l+n)) :
    mean (fun e : L ↪ Vec (l+n) => if SingletonBad e then (1:ℝ) else 0)≤
      (18*(3:ℝ)^l*Fintype.card L/(3:ℝ)^(l+n))^((Fintype.card L+5)/6) := by
  classical
  let E := codomainInjectionEquiv (L:=L) (slotEquiv l n)
  rw [← mean_equiv E.symm]
  have hfun : (fun e : L ↪ (Fin (Fintype.card (Vec n)) × Fin (Fintype.card (Vec l))) =>
      if SingletonBad (E.symm e) then (1:ℝ) else 0)=
      (fun e => if BadOccupancy (fun j => (e j).1) then 1 else 0) := by
    funext e
    congr 1
    rw [singletonBad_slots]
    simp [E,codomainInjectionEquiv]
  rw [hfun]
  have hsize : 2*Fintype.card L≤Fintype.card (Vec n)*Fintype.card (Vec l) := by
    simpa [Vec,Fintype.card_pi,ZMod.card,pow_add,Nat.mul_comm] using hr
  have ht := occupancy_probability (L:=L) hr3 hsize
  have he : mean (fun e : L ↪ (Fin (Fintype.card (Vec n)) × Fin (Fintype.card (Vec l))) =>
      if BadOccupancy (fun j => (e j).1) then (1:ℝ) else 0)=
      (Fintype.card {e : L ↪ (Fin (Fintype.card (Vec n)) × Fin (Fintype.card (Vec l))) // BadOccupancy (fun j => (e j).1)}:ℝ)/
        Fintype.card (L ↪ (Fin (Fintype.card (Vec n)) × Fin (Fintype.card (Vec l)))) := by
    simp [mean,Fintype.card_subtype]
  rw [he]
  convert ht using 1
  simp [Vec,Fintype.card_pi,ZMod.card,pow_add,mul_comm]

end Campaign.GlobalHamming
