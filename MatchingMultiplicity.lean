module
public import ExtractionControls
public import Mathlib.Data.Fintype.Perm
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

def PairHolds {L G : Type*} {h : ℕ} (group : L → G) (p : (Fin 2 × Fin h) ↪ L) : Prop :=
  ∀ i, group (p (0,i))=group (p (1,i))

def reorderPair {h : ℕ} (flips : Fin h → Equiv.Perm (Fin 2)) (order : Equiv.Perm (Fin h)) :
    Equiv.Perm (Fin 2 × Fin h) where
  toFun x := (flips x.2 x.1,order x.2)
  invFun y := ((flips (order.symm y.2)).symm y.1,order.symm y.2)
  left_inv x := by simp
  right_inv y := by simp

def reordered {L : Type*} {h : ℕ} (p : (Fin 2 × Fin h) ↪ L)
    (t : (Fin h → Equiv.Perm (Fin 2)) × Equiv.Perm (Fin h)) : (Fin 2 × Fin h) ↪ L :=
  (reorderPair t.1 t.2).toEmbedding.trans p

theorem reordered_injective {L : Type*} {h : ℕ} (p : (Fin 2 × Fin h) ↪ L) :
    Function.Injective (reordered p) := by
  rintro ⟨f,o⟩ ⟨g,u⟩ he
  have hv (b : Fin 2) (i : Fin h) : (f i b,o i)=(g i b,u i) :=
    p.injective (congrArg (fun e : (Fin 2 × Fin h) ↪ L => e (b,i)) he)
  have ho : o=u := Equiv.ext (fun i => congrArg Prod.snd (hv 0 i))
  have hf : f=g := funext (fun i => Equiv.ext (fun b => congrArg Prod.fst (hv b i)))
  exact Prod.ext hf ho

theorem pair_all_bits {L G : Type*} {h : ℕ} (group : L → G) (p : (Fin 2 × Fin h) ↪ L)
    (hp : PairHolds group p) (i : Fin h) (b c : Fin 2) : group (p (b,i))=group (p (c,i)) := by
  fin_cases b <;> fin_cases c
  · rfl
  · exact hp i
  · exact (hp i).symm
  · rfl

theorem reordered_holds {L G : Type*} {h : ℕ} (group : L → G) (p : (Fin 2 × Fin h) ↪ L)
    (hp : PairHolds group p) (t : (Fin h → Equiv.Perm (Fin 2)) × Equiv.Perm (Fin h)) :
    PairHolds group (reordered p t) := by
  intro i
  exact pair_all_bits group p hp (t.2 i) (t.1 i 0) (t.1 i 1)

/-- An unordered matching contributes at least 2^h h! distinct oriented ordered witnesses.
This factorial multiplicity is proved, not dropped in the later union bound. -/
theorem matching_multiplicity {L G : Type*} [Fintype L] {h : ℕ} (group : L → G)
    (p : (Fin 2 × Fin h) ↪ L) (hp : PairHolds group p) :
    2^h*h.factorial≤Fintype.card {q : (Fin 2 × Fin h) ↪ L // PairHolds group q} := by
  let encode : ((Fin h → Equiv.Perm (Fin 2)) × Equiv.Perm (Fin h)) →
      {q : (Fin 2 × Fin h) ↪ L // PairHolds group q} :=
    fun t => ⟨reordered p t,reordered_holds group p hp t⟩
  have hi : Function.Injective encode := by
    intro a b he
    exact reordered_injective p (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective encode hi
  simpa [Fintype.card_perm,Fintype.card_fun] using hc

end Campaign.OccupancyProbability
