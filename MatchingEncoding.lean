module
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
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

/-- Every mate is required to share its actual group with its specified exposed anchor.
No independence is asserted: `e` is a single injection of all original labels. -/
def SameGroups {S G : Type*} {q h : ℕ} (group : S → G) (anchor : Fin h → Fin q)
    (e : (Fin q ⊕ Fin h) ↪ S) : Prop :=
  ∀ i, group (e (Sum.inr i))=group (e (Sum.inl (anchor i)))

def exposedBase {S : Type*} {q h : ℕ} (e : (Fin q ⊕ Fin h) ↪ S) : Fin q ↪ S :=
  ⟨fun i => e (Sum.inl i),fun _ _ he => Sum.inl.inj (e.injective he)⟩

/-- Literal encoding: retain the exposed original slots, and each mate's actual slot
inside its anchor's group. Injectivity is not discarded in the sample space. -/
def matchingEncoding {S G : Type*} {q h : ℕ} (group : S → G) (anchor : Fin h → Fin q)
    (e : {e : (Fin q ⊕ Fin h) ↪ S // SameGroups group anchor e}) :
    Σ b : Fin q ↪ S, (i : Fin h) → {x : S // group x=group (b (anchor i))} :=
  ⟨exposedBase e.1,fun i => ⟨e.1 (Sum.inr i),e.2 i⟩⟩

theorem matchingEncoding_injective {S G : Type*} {q h : ℕ}
    (group : S → G) (anchor : Fin h → Fin q) :
    Function.Injective (matchingEncoding group anchor) := by
  intro e f he
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  cases x with
  | inl i => exact congrArg (fun z => z.1 i) he
  | inr i => exact congrArg (fun z => (z.2 i).1) he

/-- Exact counting inequality for the uniform without-replacement sample space.
The fibers are actual fibers of `group`; no conditional-probability premise occurs. -/
theorem matching_count {S G : Type*} [Fintype S] {q h A : ℕ}
    (group : S → G) (anchor : Fin h → Fin q)
    (hfiber : ∀ g, Fintype.card {x : S // group x=g}≤A) :
    Fintype.card {e : (Fin q ⊕ Fin h) ↪ S // SameGroups group anchor e} ≤
      (Fintype.card S).descFactorial q*A^h := by
  classical
  have hi := Fintype.card_le_of_injective (matchingEncoding group anchor)
    (matchingEncoding_injective group anchor)
  apply hi.trans
  rw [Fintype.card_sigma]
  calc
    (∑ b : Fin q ↪ S, Fintype.card ((i : Fin h) → {x : S // group x=group (b (anchor i))})) ≤
        ∑ _b : Fin q ↪ S, A^h := by
      apply Finset.sum_le_sum
      intro b _
      rw [Fintype.card_pi]
      calc
        (∏ i : Fin h, Fintype.card {x : S // group x=group (b (anchor i))}) ≤
            ∏ _i : Fin h, A := Finset.prod_le_prod' (fun i _ => hfiber (group (b (anchor i))))
        _ = A^h := by simp
    _ = (Fintype.card S).descFactorial q*A^h := by simp

end Campaign.InjectionMatching
