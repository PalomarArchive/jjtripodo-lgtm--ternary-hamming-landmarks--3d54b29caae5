module
public import OriginalLabels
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

/-- The actual regular partition has exactly A slots in each group. -/
def groupFiberEquiv {G : Type*} (A : ℕ) (g : G) :
    {x : G × Fin A // x.1=g} ≃ Fin A where
  toFun x := x.1.2
  invFun a := ⟨(g,a),rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact x.2.symm
    · rfl
  right_inv a := rfl

theorem group_fiber_card {G : Type*} [Fintype G] (A : ℕ) (g : G) :
    Fintype.card {x : G × Fin A // x.1=g}=A := by
  simpa using Fintype.card_congr (groupFiberEquiv A g)

/-- Literal finite counting for an arbitrary fixed matching in a uniform injection
into B groups of A slots. The denominator is the falling factorial, not (BA)^r. -/
theorem uniform_partition_matching_bound {L : Type*} [Fintype L] {B A h : ℕ}
    (mate : Fin h ↪ L) (anchor : Fin h → L) (hdisjoint : ∀ i j, anchor i≠mate j)
    (hr : Fintype.card L≤B*A) :
    (Fintype.card {e : L ↪ (Fin B × Fin A) // ∀ i, (e (mate i)).1=(e (anchor i)).1}:ℝ)/
      ((B*A).descFactorial (Fintype.card L):ℝ) ≤
      ((A:ℝ)/(B*A-Fintype.card L+1:ℕ))^h := by
  have ht := original_matching_mass_le (S:=Fin B × Fin A) Prod.fst mate anchor hdisjoint
    (fun g => (group_fiber_card A g).le) (by simpa using hr)
  convert ht using 1 <;> simp only [originalMatchingMass,Fintype.card_embedding_eq,Fintype.card_prod,Fintype.card_fin]
  congr 2
  exact congrArg (fun i : Fintype _ => @Fintype.card _ i) (Subsingleton.elim _ _)

/-- The usual M-r+1 denominator is positive for every nonempty injection sample,
including empty label families and zero pairs. -/
theorem denominator_pos (M r : ℕ) (_hr : r≤M) : 0<M-r+1 := by omega

end Campaign.InjectionMatching
