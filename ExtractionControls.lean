module
public import BadOccupancyMatching
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Campaign.OccupancyExtraction
attribute [local instance] Classical.propDecidable

/-- Triple fibers are exactly the sharp case in k<=3 floor(k/2). -/
theorem triple_pairing_constant : (3:ℕ)=3*(3/2) := by norm_num

theorem ceiling_boundary_three : ((3:ℕ)+5)/6=1 := by norm_num
theorem ceiling_boundary_seven : ((7:ℕ)+5)/6=2 := by norm_num

/-- Every original label is singleton for the identity partition. -/
theorem identity_singletons (r : ℕ) : singletonCount (fun x : Fin r => x)=r := by
  simp [singletonCount,Fiber]

/-- The actual three-label one-group partition is bad and supplies a pair. -/
theorem triple_one_group :
    BadOccupancy (fun _ : Fin 3 => ()) ∧
      ∃ e : (Fin 2 × Fin 1) ↪ Fin 3, ∀ i, (fun _ : Fin 3 => ()) (e (0,i))=() := by
  have hb : BadOccupancy (fun _ : Fin 3 => ()) := by
    left
    norm_num [singletonCount,Fiber]
  refine ⟨hb,?_⟩
  obtain ⟨e,he⟩ := bad_occupancy_matching (fun _ : Fin 3 => ()) (by norm_num) hb
  exact ⟨e,fun _ => rfl⟩

end Campaign.OccupancyExtraction
