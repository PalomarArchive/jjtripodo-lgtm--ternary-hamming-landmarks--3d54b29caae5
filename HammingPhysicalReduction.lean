module
public import HammingPhysicalBound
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

def landmarkGram {d : ℕ} (S : Finset (Fin d → ZMod 3)) (i j : ↥S) : ℤ :=
   (if i = j then (S.card : ℤ) else 0) + 3*(hammingDist i.1 j.1 : ℤ) - (2*(d : ℤ)+1)

/-- For physically saturated ordinary landmark sets, only the complementary
projector multiplication and dimension identities remain as inputs. -/
theorem logarithmic_excess_from_projector {d : ℕ} (hd : 2 ≤ d)
    (S : Finset (Fin d → ZMod 3)) (hn : S.Nonempty)
    (hs : ∀ x y : Fin d → ZMod 3, x ≠ y →
      2*S.card ≤ 3*(S.filter (fun w => hammingDist w x ≠ hammingDist w y)).card)
    (hr : Module.finrank ℚ (Submodule.span ℚ
      (Set.range (fun i j => (landmarkGram S i j : ℚ)))) ≤ S.card-(2*d+1))
    (hprod : ∀ i j : ↥S, (∑ k, landmarkGram S i k * landmarkGram S j k) =
      (S.card : ℤ) * landmarkGram S i j) :
    S.card^3 ≤ 2^(5*(S.card-(2*d+1))) := by
  classical
  let h := S.card-(2*d+1)
  have hrao := rao S hn hs
  have hcast : (h : ℤ) = (S.card : ℤ)-(2*(d : ℤ)+1) := by dsimp [h]; omega
  have hdiag (i : ↥S) : landmarkGram S i i = h := by
    rw [hcast]
    simp [landmarkGram]
  have hrows : Function.Injective (landmarkGram S) := by
    intro i j he
    by_contra hne
    have hnij : i.1 ≠ j.1 := fun heq => hne (Subtype.ext heq)
    obtain ⟨w,hw,hwi,hwj,hwd⟩ := external hd S hn hs i.1 j.1 hnij
    let k : ↥S := ⟨w,hw⟩
    have hik : i ≠ k := fun e => hwi (congrArg Subtype.val e.symm)
    have hjk : j ≠ k := fun e => hwj (congrArg Subtype.val e.symm)
    have eq := congrFun he k
    simp only [landmarkGram, if_neg hik, if_neg hjk, zero_add] at eq
    have ed : hammingDist i.1 w = hammingDist j.1 w := by
      change (3*(hammingDist i.1 w : ℤ) - (2*(d : ℤ)+1)) =
        (3*(hammingDist j.1 w : ℤ) - (2*(d : ℤ)+1)) at eq
      omega
    apply hwd
    simpa only [hammingDist_comm w] using ed
  have hmod (i j : ↥S) (hij : i ≠ j) : (3 : ℤ) ∣ (h : ℤ) - landmarkGram S i j := by
    obtain ⟨m,hm⟩ := nine_dvd hd S hs
    refine ⟨3*(m : ℤ)-(hammingDist i.1 j.1 : ℤ), ?_⟩
    simp only [hcast, landmarkGram, if_neg hij, zero_add]
    omega
  have hb := projector_entry_bounds h S.card (Finset.card_pos.mpr hn) (landmarkGram S) hdiag hprod hrows
  simpa [h] using integer_projector_log_bound h (landmarkGram S) hr hdiag hb hmod

end TernaryLower
#print axioms TernaryLower.logarithmic_excess_from_projector
