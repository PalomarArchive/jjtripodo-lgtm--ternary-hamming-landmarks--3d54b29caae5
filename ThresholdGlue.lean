module
public import SaturationJoin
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
set_option maxRecDepth 2000
namespace Campaign.GlobalHamming
open scoped BigOperators
open Campaign.TriangularHamming Campaign.FiniteConcentration
attribute [local irreducible] blocks analyticC

/-- Abstract finite-threshold glue keeps all large closed exponents symbolic. -/
lemma finite_threshold_glue (N a : ℕ)
    (hlarge : ∀d : ℕ,N≤d → ∃S : Finset (Fin d → F3),S.Nonempty ∧ S.card≤a*d ∧ Saturates S)
    (d : ℕ) (hd : 0<d) :
    ∃S : Finset (Fin d → F3),S.Nonempty ∧ S.card≤(a+3^N)*d ∧ Saturates S := by
  classical
  by_cases hN : N≤d
  · obtain ⟨S,hn,hc,hs⟩ := hlarge d hN
    exact ⟨S,hn,hc.trans (Nat.mul_le_mul_right d (Nat.le_add_right _ _)),hs⟩
  · refine ⟨Finset.univ,Finset.univ_nonempty,?_,full_cube_saturates d⟩
    have hpow : 3^d≤3^N := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (Nat.lt_of_not_ge hN))
    have hc : (Finset.univ : Finset (Fin d → F3)).card=3^d := by simp [Fintype.card_pi,ZMod.card]
    rw [hc]
    calc
      _≤3^N := hpow
      _≤a+3^N := Nat.le_add_left _ _
      _≤(a+3^N)*d := Nat.le_mul_of_pos_right _ hd

lemma exists_from_finite_threshold (N a : ℕ)
    (hlarge : ∀d : ℕ,N≤d → ∃S : Finset (Fin d → F3),S.Nonempty ∧ S.card≤a*d ∧ Saturates S) :
    ∃K : ℕ,∀d : ℕ,0<d → ∃S : Finset (Fin d → F3),S.Nonempty ∧ S.card≤K*d ∧ Saturates S := by
  exact ⟨a+3^N,finite_threshold_glue N a hlarge⟩

end Campaign.GlobalHamming
