module
public import Balance
@[expose] public section

namespace Campaign.TriangularHamming

abbrev RowIndex (m : ℕ) := Vec m × F3

def symbol {m : ℕ} (g : Phases m) (c : F3) (v : Vec m) (r : RowIndex m) : F3 :=
  r.2 + c + kernel g r.1 v

noncomputable def pairFiberEquiv {m : ℕ} (g : Phases m) (v w : Vec m)
    (c e a b : F3) :
    {r : RowIndex m // symbol g c v r = a ∧ symbol g e w r = b} ≃
    {u : Vec m // kernel g u v - kernel g u w = a-b-(c-e)} where
  toFun r := ⟨r.val.1, by
    have h1 := r.property.1
    have h2 := r.property.2
    unfold symbol at h1 h2
    linear_combination h1 - h2⟩
  invFun u := ⟨(u.val, a-c-kernel g u v), by
    constructor
    · simp only [symbol]; ring
    · have hu := u.property
      simp only [symbol]
      linear_combination -hu⟩
  left_inv r := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h := r.property.1
      unfold symbol at h
      simp only
      linear_combination -h
  right_inv u := by apply Subtype.ext; rfl

theorem pair_count {m : ℕ} (g : Phases m) (v w : Vec m) (h : v ≠ w)
    (c e a b : F3) :
    Fintype.card {r : RowIndex m // symbol g c v r = a ∧ symbol g e w r = b}
      = 3^m / 3 := by
  rw [Fintype.card_congr (pairFiberEquiv g v w c e a b)]
  exact column_difference_balanced g v w h _

noncomputable def singleFiberEquiv {m : ℕ} (g : Phases m) (v : Vec m)
    (c a : F3) : {r : RowIndex m // symbol g c v r = a} ≃ Vec m where
  toFun r := r.val.1
  invFun u := ⟨(u, a-c-kernel g u v), by simp only [symbol]; ring⟩
  left_inv r := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h := r.property
      unfold symbol at h
      simp only
      linear_combination -h
  right_inv u := rfl

theorem single_count {m : ℕ} (g : Phases m) (v : Vec m) (c a : F3) :
    Fintype.card {r : RowIndex m // symbol g c v r = a} = 3^m := by
  rw [Fintype.card_congr (singleFiberEquiv g v c a)]
  simp [Vec, Fintype.card_pi, ZMod.card]

/-- The columns keep their supplied original labels and independent offsets. -/
def physicalRow {m d : ℕ} (g : Phases m) (columns : Fin d → Vec m)
    (offset : Fin d → F3) (r : RowIndex m) : Fin d → F3 :=
  fun j => symbol g (offset j) (columns j) r

theorem original_label_pair_count {m d : ℕ} (g : Phases m)
    (columns : Fin d → Vec m) (hinj : Function.Injective columns)
    (offset : Fin d → F3) (j k : Fin d) (hjk : j ≠ k) (a b : F3) :
    Fintype.card {r : RowIndex m // physicalRow g columns offset r j = a ∧
      physicalRow g columns offset r k = b} = 3^m / 3 := by
  exact pair_count g (columns j) (columns k) (hinj.ne hjk) _ _ _ _

theorem original_label_single_count {m d : ℕ} (g : Phases m)
    (columns : Fin d → Vec m) (offset : Fin d → F3) (j : Fin d) (a : F3) :
    Fintype.card {r : RowIndex m // physicalRow g columns offset r j = a} = 3^m := by
  exact single_count g (columns j) (offset j) a

theorem row_index_card (m : ℕ) : Fintype.card (RowIndex m) = 3 * 3^m := by
  simp [RowIndex, Vec, Fintype.card_pi, ZMod.card, Nat.mul_comm]

end Campaign.TriangularHamming
