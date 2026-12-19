module
public import TableControls
public import ProbabilityControls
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
open Campaign.FiniteConcentration Campaign.InjectionMatching
attribute [local instance] Classical.propDecidable

/-- A dependent finite product with genuinely equal completion counts has the
uniform base marginal. Positivity of that completion count is explicit and paid below. -/
theorem mean_sigma_constant_fibers {A : Type*} [Fintype A] (B : A → Type*) [∀ a, Fintype (B a)]
    (k : ℕ) (hk : 0<k) (hcard : ∀ a, Fintype.card (B a)=k) (f : A → ℝ) :
    mean (fun x : Sigma B => f x.1)=mean f := by
  unfold mean
  rw [Fintype.sum_sigma,Fintype.card_sigma]
  simp_rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul]
  rw [← Finset.mul_sum]
  have hkr : (k:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hk
  field_simp
  norm_cast

/-- Restricting one uniform WITHOUT-REPLACEMENT sample to its actual active labels
is exactly uniform on active injections. Equal completion fibers are derived. -/
theorem sum_injection_marginal {A C S : Type*} [Fintype A] [Fintype C] [Fintype S]
    (hsize : Fintype.card A+Fintype.card C≤Fintype.card S) (F : (A ↪ S) → ℝ) :
    mean (fun e : (A ⊕ C) ↪ S => F (Function.Embedding.inl.trans e))=mean F := by
  classical
  let E := (Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted (α:=A) (β:=C) (γ:=S))
  rw [← mean_equiv E.symm]
  have hp : (fun x : (a : A ↪ S) × (C ↪ ↥(Set.range a)ᶜ) =>
      F (Function.Embedding.inl.trans (E.symm x)))=(fun x => F x.1) := by
    funext x
    congr 1
  rw [hp]
  apply mean_sigma_constant_fibers (fun a : A ↪ S => C ↪ ↥(Set.range a)ᶜ)
    ((Fintype.card S-Fintype.card A).descFactorial (Fintype.card C))
  · apply Nat.descFactorial_pos.mpr
    omega
  · intro a
    rw [Fintype.card_embedding_eq,Fintype.card_compl_set,Fintype.card_range]

/-- Exact original-label restriction, with no assumed exposure law. -/
theorem original_injection_marginal {L S : Type*} [Fintype L] [Fintype S]
    (p : L → Prop) (hsize : Fintype.card L≤Fintype.card S)
    (F : ({x : L // p x} ↪ S) → ℝ) :
    mean (fun e : L ↪ S => F ((Function.Embedding.subtype p).trans e))=mean F := by
  classical
  let E : ({x : L // p x} ⊕ {x : L // ¬p x}) ≃ L := Equiv.sumCompl p
  let R := relabelInjection (S:=S) E
  rw [← mean_equiv R.symm]
  have he : (fun e : ({x : L // p x} ⊕ {x : L // ¬p x}) ↪ S =>
      F ((Function.Embedding.subtype p).trans (R.symm e)))=
      (fun e => F (Function.Embedding.inl.trans e)) := by
    funext e
    congr 1
    ext x
    simp [R,relabelInjection,E]
  rw [he]
  apply sum_injection_marginal
  have hc := Fintype.card_congr E
  simp only [Fintype.card_sum] at hc
  omega

end Campaign.GlobalHamming
