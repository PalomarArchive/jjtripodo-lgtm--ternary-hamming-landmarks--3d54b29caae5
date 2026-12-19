module
public import GlobalSaturation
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
open Campaign.TriangularHamming

lemma empty_set_not_admitted (d : ℕ) : ¬(∅ : Finset (Fin d → F3)).Nonempty := by simp

lemma dimension_one_full_cube_card :
    (Finset.univ : Finset (Fin 1 → F3)).card=3 := by simp [Fintype.card_pi,ZMod.card]

lemma dimension_one_full_cube_saturates :
    Saturates (Finset.univ : Finset (Fin 1 → F3)) := full_cube_saturates 1

lemma positive_dimension_has_nonempty_saturating_set (d : ℕ) (hd : 0<d) :
    ∃S : Finset (Fin d → F3),S.Nonempty ∧ Saturates S := by
  obtain ⟨K,hK⟩ := exists_linear_hamming_saturating_sets
  obtain ⟨S,hn,_,hs⟩ := hK d hd
  exact ⟨S,hn,hs⟩

lemma large_family_exact_distinct_card {m d : ℕ}
    (W : Fin blocks → BlockSample m (Fin d)) (hsmall : 3^m<3*d)
    (hc : ¬CrossCollision W) : (familySet W).card=3*blocks*3^m :=
  familySet_card W hsmall hc

end Campaign.GlobalHamming
