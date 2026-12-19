module
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.StdBasis
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace TernaryLower
open MvPolynomial

private noncomputable def degreeEquiv (σ : Type) (s : ℕ) :
    {d : σ →₀ ℕ // d.degree = s} ≃ Sym σ s where
  toFun d := ⟨d.1.toMultiset, by
    simpa only [Finsupp.card_toMultiset, Finsupp.degree_apply, Finsupp.sum, id_eq] using d.2⟩
  invFun u := by
    classical
    exact ⟨u.1.toFinsupp, by
      have h := Finsupp.card_toMultiset u.1.toFinsupp
      rw [Multiset.toFinsupp_toMultiset] at h
      exact h.symm.trans u.2⟩
  left_inv d := by
    classical
    apply Subtype.ext
    exact Finsupp.toMultiset_toFinsupp _
  right_inv u := by
    classical
    apply Subtype.ext
    exact Multiset.toFinsupp_toMultiset _

/-- Homogeneous rational interpolation bounds the number of distinct sample
sites by the exact monomial count. No independence premise is assumed. -/
theorem homogeneous_interpolation_count {ι : Type} [Fintype ι] [DecidableEq ι] (h s : ℕ)
    (x : ι → Option (Fin h) → ℚ)
    (P : ι → MvPolynomial (Option (Fin h)) ℚ)
    (hp : ∀ i, (P i).IsHomogeneous s)
    (hv : ∀ i j, eval (x j) (P i) = if i = j then 1 else 0)
    :
    Fintype.card ι ≤ (h+s).choose s := by
  classical
  let σ := Option (Fin h)
  let V := homogeneousSubmodule σ ℚ s
  let Ps : ι → V := fun i => ⟨P i, hp i⟩
  let E : V →ₗ[ℚ] ι → ℚ := LinearMap.pi fun j =>
    (aeval (x j)).toLinearMap.comp V.subtype
  have eh : E ∘ Ps = Pi.basisFun ℚ ι := by
    funext i j
    rw [Pi.basisFun_apply, Pi.single_apply]
    change eval (x j) (P i) = if j = i then 1 else 0
    by_cases he : i = j
    · subst j; simpa using hv i i
    · simpa only [if_neg he, if_neg (Ne.symm he)] using hv i j
  have indep : LinearIndependent ℚ Ps := by
    apply LinearIndependent.of_comp E
    rw [eh]
    exact (Pi.basisFun ℚ ι).linearIndependent
  let T := { d : σ →₀ ℕ | d.degree = s }
  letI : Fintype T := Fintype.ofEquiv (Sym σ s) (degreeEquiv σ s).symm
  letI : FiniteDimensional ℚ V := by
    rw [show V = AddMonoidAlgebra.supported ℚ ℚ T from
      homogeneousSubmodule_eq_finsupp_supported σ ℚ s]
    exact FiniteDimensional.of_injective (AddMonoidAlgebra.supportedEquivFinsupp (R := ℚ) T).toLinearMap
      (AddMonoidAlgebra.supportedEquivFinsupp (R := ℚ) T).injective
  have dim_eq : Module.finrank ℚ V = (h+s).choose s := by
    rw [show V = AddMonoidAlgebra.supported ℚ ℚ T from
      homogeneousSubmodule_eq_finsupp_supported σ ℚ s]
    calc
      _ = Module.finrank ℚ (T →₀ ℚ) := (AddMonoidAlgebra.supportedEquivFinsupp (R := ℚ) T).finrank_eq
      _ = Fintype.card T  := Module.finrank_finsupp_self ℚ
      _ = Fintype.card (Sym σ s) := Fintype.card_congr (degreeEquiv σ s)
      _ = _ := by rw [Sym.card_sym_eq_choose]; simp [σ]
  exact indep.fintype_card_le_finrank.trans_eq dim_eq

end TernaryLower
#print axioms TernaryLower.homogeneous_interpolation_count
