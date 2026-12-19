module
public import BlockLaw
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
open Campaign.TriangularHamming Campaign.FiniteConcentration
attribute [local instance] Classical.propDecidable

theorem function_restriction_mean {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A]
    (p : L → Prop) (F : ({x : L // p x} → A) → ℝ) :
    mean (fun c : L → A => F (fun j => c j.1))=mean F := by
  classical
  let E := Equiv.piEquivPiSubtypeProd p (fun _ : L => A)
  have he := mean_equiv E (fun x => F x.1)
  change mean (fun c : L → A => F (fun j => c j.1))=mean (fun x : ({x : L // p x} → A) × ({x : L // ¬p x} → A) => F x.1) at he
  rw [he,mean_prod]
  simp

def restrictSample {m : ℕ} {L : Type*} (p : L → Prop) (x : BlockSample m L) :
    BlockSample m {j : L // p j} :=
  ((Function.Embedding.subtype p).trans x.1,(fun j => x.2.1 j.1,x.2.2))

/-- The exact active-support pushforward of the ACTUAL full sampler is uniform.
Both the without-replacement completion law and column-shift marginal are derived. -/
theorem active_sampler_mean {m : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (p : L → Prop) (hd : Fintype.card L≤3^m)
    (F : BlockSample m {j : L // p j} → ℝ) :
    mean (fun x : BlockSample m L => F (restrictSample p x))=mean F := by
  classical
  rw [mean_prod,mean_prod]
  have he (e : L ↪ Vec m) :
      mean (fun x : (L → F3) × Phases m => F (restrictSample p (e,x)))=
      mean (fun x : ({j : L // p j} → F3) × Phases m => F ((Function.Embedding.subtype p).trans e,x)) := by
    rw [mean_prod,mean_prod]
    exact function_restriction_mean p (fun c => mean (fun g : Phases m => F ((Function.Embedding.subtype p).trans e,c,g)))
  simp_rw [he]
  exact original_injection_marginal p (by simpa [Vec,Fintype.card_pi,ZMod.card] using hd)
    (fun e => mean (fun x : ({j : L // p j} → F3) × Phases m => F (e,x)))

end Campaign.GlobalHamming
