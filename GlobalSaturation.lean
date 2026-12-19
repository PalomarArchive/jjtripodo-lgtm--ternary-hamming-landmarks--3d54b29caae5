module
public import LargeAdmission
public import ThresholdGlue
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

/-- One explicit absolute constant; its finite small-dimensional term is not evaluated. -/
noncomputable def universalK : ℕ := 9*blocks+3^(3^blocks)

/-- Ordinary Hamming-distance saturation, with no sampler or analytic premises. -/
theorem exists_linear_hamming_saturating_sets :
    ∃K : ℕ,∀d : ℕ,0<d → ∃S : Finset (Fin d → F3),
      S.Nonempty ∧ S.card≤K*d ∧
      ∀x y : Fin d → F3,x≠y →
        2*S.card≤3*(S.filter (fun w=>hammingDist w x≠hammingDist w y)).card := by
  obtain ⟨K,hK⟩ := exists_from_finite_threshold (3^blocks) (9*blocks)
    (fun _ h=>large_dimension_saturating_set h)
  refine ⟨K,?_⟩
  intro d hd
  obtain ⟨S,hn,hc,hs⟩ := hK d hd
  exact ⟨S,hn,hc,hs⟩

end Campaign.GlobalHamming
