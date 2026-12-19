module
public import Mathlib.LinearAlgebra.Matrix.Rank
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
open scoped Matrix

/-- A split pair of rational matrices with BA = n I produces a scaled
projector G of row rank at most ambient dimension minus the inner dimension. -/
theorem split_projector {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (n : ℚ) (hn : n ≠ 0)
    (A : Matrix ι α ℚ) (B : Matrix α ι ℚ)
    (hab : B*A = n • (1 : Matrix α α ℚ)) :
    let G : Matrix ι ι ℚ := n • 1 - A*B
    G*G = n • G ∧ G.rank ≤ Fintype.card ι - Fintype.card α := by
  let G : Matrix ι ι ℚ := n • 1 - A*B
  change G*G = n • G ∧ G.rank ≤ _
  have hGA : G*A = 0 := by
    change (n • (1 : Matrix ι ι ℚ) - A*B)*A = 0
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hab,
      Matrix.mul_smul, Matrix.mul_one, sub_self]
  constructor
  · change G*(n • 1 - A*B) = n • G
    rw [mul_sub, ← Matrix.mul_assoc, hGA]
    simp
  · have hcomp : G.mulVecLin.comp A.mulVecLin = 0 := by
      rw [← Matrix.mulVecLin_mul, hGA]
      simp
    have hbcomp : B.mulVecLin.comp A.mulVecLin = n • LinearMap.id := by
      rw [← Matrix.mulVecLin_mul, hab]
      ext v j
      simp
    have hA : Function.Injective A.mulVecLin := by
      intro x y hxy
      have eq := congrArg B.mulVecLin hxy
      have ee (v : α → ℚ) : B.mulVecLin (A.mulVecLin v) = n • v :=
        LinearMap.congr_fun hbcomp v
      rw [ee x, ee y] at eq
      exact smul_right_injective _ hn eq
    have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker G.mulVecLin := by
      rintro x ⟨y,rfl⟩
      exact LinearMap.congr_fun hcomp y
    have dimA := (LinearEquiv.ofInjective A.mulVecLin hA).finrank_eq
    have dimle := Submodule.finrank_mono hle
    have dimG := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    rw [Matrix.rank]
    simp at dimA dimG
    omega

end TernaryLower
#print axioms TernaryLower.split_projector
