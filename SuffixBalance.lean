module
public import OrthogonalArray
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section

namespace Campaign.TriangularHamming
open scoped BigOperators

def tail {l n : ℕ} (v : Vec (l+n)) : Vec n := fun i => v (Fin.natAdd l i)

theorem append_shift {l n : ℕ} (a : Vec l) (b : Vec n) (k : Fin n) (c : F3) :
    Fin.append a (shift k c b) = shift (Fin.natAdd l k) c (Fin.append a b) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left, shift_away, Fin.append_left]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  · intro j
    rw [Fin.append_right]
    by_cases h : j = k
    · subst j; simp
    · rw [shift_away _ _ _ _ h, shift_away, Fin.append_right]
      intro he
      apply h
      apply Fin.ext
      have hv := congrArg Fin.val he
      simp only [Fin.val_natAdd] at hv
      omega

theorem suffix_difference_balanced {l n : ℕ} (g : Phases (l+n)) (a : Vec l)
    (v w : Vec (l+n)) (h : tail v ≠ tail w) (s : F3) :
    Fintype.card {b : Vec n // kernel g (Fin.append a b) v -
      kernel g (Fin.append a b) w = s} = 3^n / 3 := by
  obtain ⟨k, hk, hh⟩ := exists_highest_difference (tail v) (tail w) h
  have hfull : ∀ i : Fin (l+n), Fin.natAdd l k < i → v i = w i := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j hj
      have hjv : l+k.val < j.val := hj
      omega
    · intro j hj
      apply hh j
      change l+k.val < l+j.val at hj
      change k.val < j.val
      omega
  apply balanced_fiber_card _ k (tail v k-tail w k) (sub_ne_zero.mpr hk)
  intro b c
  rw [append_shift]
  exact column_shift g v w (Fin.natAdd l k) hfull (Fin.append a b) c

def sliceSymbol {l n : ℕ} (g : Phases (l+n)) (a : Vec l) (v : Vec (l+n))
    (offset : F3) (r : RowIndex n) : F3 :=
  r.2 + offset + kernel g (Fin.append a r.1) v

noncomputable def slicePairEquiv {l n : ℕ} (g : Phases (l+n)) (a : Vec l)
    (v w : Vec (l+n)) (c e s t : F3) :
    {r : RowIndex n // sliceSymbol g a v c r = s ∧ sliceSymbol g a w e r = t} ≃
    {b : Vec n // kernel g (Fin.append a b) v-kernel g (Fin.append a b) w = s-t-(c-e)} where
  toFun r := ⟨r.val.1, by
    have h1 := r.property.1
    have h2 := r.property.2
    unfold sliceSymbol at h1 h2
    linear_combination h1-h2⟩
  invFun b := ⟨(b.val, s-c-kernel g (Fin.append a b) v), by
    constructor
    · simp only [sliceSymbol]; ring
    · have h := b.property
      simp only [sliceSymbol]
      linear_combination -h⟩
  left_inv r := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · have h := r.property.1
      unfold sliceSymbol at h
      simp only
      linear_combination -h
  right_inv b := by apply Subtype.ext; rfl

theorem slice_pair_count {l n : ℕ} (g : Phases (l+n)) (a : Vec l)
    (v w : Vec (l+n)) (h : tail v ≠ tail w) (c e s t : F3) :
    Fintype.card {r : RowIndex n // sliceSymbol g a v c r = s ∧ sliceSymbol g a w e r = t}
      = 3^n / 3 := by
  rw [Fintype.card_congr (slicePairEquiv g a v w c e s t)]
  exact suffix_difference_balanced g a v w h _

noncomputable def sliceSingleEquiv {l n : ℕ} (g : Phases (l+n)) (a : Vec l)
    (v : Vec (l+n)) (c s : F3) :
    {r : RowIndex n // sliceSymbol g a v c r = s} ≃ Vec n where
  toFun r := r.val.1
  invFun b := ⟨(b, s-c-kernel g (Fin.append a b) v), by simp only [sliceSymbol]; ring⟩
  left_inv r := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · have h := r.property
      unfold sliceSymbol at h
      simp only
      linear_combination -h
  right_inv b := rfl

theorem slice_single_count {l n : ℕ} (g : Phases (l+n)) (a : Vec l)
    (v : Vec (l+n)) (c s : F3) :
    Fintype.card {r : RowIndex n // sliceSymbol g a v c r = s} = 3^n := by
  rw [Fintype.card_congr (sliceSingleEquiv g a v c s)]
  simp [Vec, Fintype.card_pi, ZMod.card]

end Campaign.TriangularHamming
