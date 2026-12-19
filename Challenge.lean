module
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

namespace Campaign.TriangularHamming
abbrev F3 := ZMod 3
end Campaign.TriangularHamming

namespace TernaryLower
abbrev TernaryWord (d : ℕ) := Fin d → ZMod 3
/-- A set of distinct landmarks distinguishes every distinct endpoint pair by at least two thirds of its members, with ordinary Hamming distance. -/
def Saturated {d : ℕ} (S : Finset (TernaryWord d)) : Prop :=
  ∀ x y, x ≠ y →
    2*S.card ≤ 3*(S.filter (fun w => hammingDist w x ≠ hammingDist w y)).card
end TernaryLower

namespace Campaign.GlobalHamming
open Campaign.TriangularHamming
/-- There are saturated landmark sets of size O(d) in every positive dimension, and every such set in dimension at least two satisfies the logarithmically strengthened lower bound. -/
theorem manuscript_two_sided :
    (∃ K : ℕ, ∀ d : ℕ, 0 < d → ∃ S : Finset (Fin d → F3), S.Nonempty ∧
      S.card ≤ K*d ∧ TernaryLower.Saturated S) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ S : Finset (Fin d → F3), S.Nonempty →
      TernaryLower.Saturated S →
      (2*d+1 : ℕ) + (3/5 : ℝ) * (Real.log S.card / Real.log 2) ≤ (S.card : ℝ)) := by sorry
end Campaign.GlobalHamming
