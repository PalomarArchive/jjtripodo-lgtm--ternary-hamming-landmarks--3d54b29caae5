module
public import Triangular
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

namespace Campaign.TriangularHamming
open scoped BigOperators

noncomputable def fiberShiftEquiv {m : ℕ} (f : Vec m → F3) (k : Fin m) (c : F3)
    (hc : c ≠ 0) (hf : ∀ u a, f (shift k a u) = f u + a*c) (s t : F3) :
    {u // f u = s} ≃ {u // f u = t} where
  toFun u := ⟨shift k ((t-s)/c) u, by
    rw [hf, u.property, div_mul_cancel₀ _ hc]; ring⟩
  invFun u := ⟨shift k (-((t-s)/c)) u, by
    rw [hf, u.property, neg_mul, div_mul_cancel₀ _ hc]; ring⟩
  left_inv u := by apply Subtype.ext; simp
  right_inv u := by apply Subtype.ext; simp

theorem balanced_fiber_card {m : ℕ} (f : Vec m → F3) (k : Fin m) (c : F3)
    (hc : c ≠ 0) (hf : ∀ u a, f (shift k a u) = f u + a*c) (s : F3) :
    Fintype.card {u // f u = s} = 3^m / 3 := by
  classical
  have heq (t : F3) : Fintype.card {u // f u = t} = Fintype.card {u // f u = s} :=
    Fintype.card_congr (fiberShiftEquiv f k c hc hf t s)
  have htotal := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at htotal
  simp_rw [heq] at htotal
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card,
    Fintype.card_pi, Fintype.card_fin, Finset.prod_const] at htotal
  omega

theorem exists_highest_difference {m : ℕ} (v w : Vec m) (h : v ≠ w) :
    ∃ k, v k ≠ w k ∧ ∀ i, k < i → v i = w i := by
  classical
  let s := Finset.univ.filter (fun k => v k ≠ w k)
  have hs : s.Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact ⟨k, by simp [s, hk]⟩
  refine ⟨s.max' hs, ?_, ?_⟩
  · have hm := Finset.max'_mem s hs
    simpa [s] using hm
  · intro i hi
    by_contra hn
    have him : i ∈ s := by simp [s, hn]
    have hb := Finset.le_max' s i him
    exact (not_lt_of_ge hb) hi

theorem exists_lowest_difference {m : ℕ} (u w : Vec m) (h : u ≠ w) :
    ∃ k, u k ≠ w k ∧ ∀ i, i < k → u i = w i := by
  classical
  let s := Finset.univ.filter (fun k => u k ≠ w k)
  have hs : s.Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact ⟨k, by simp [s, hk]⟩
  refine ⟨s.min' hs, ?_, ?_⟩
  · have hm := Finset.min'_mem s hs
    simpa [s] using hm
  · intro i hi
    by_contra hn
    have him : i ∈ s := by simp [s, hn]
    have hb := Finset.min'_le s i him
    exact (not_lt_of_ge hb) hi

theorem column_difference_balanced {m : ℕ} (g : Phases m) (v w : Vec m)
    (h : v ≠ w) (s : F3) :
    Fintype.card {u // kernel g u v - kernel g u w = s} = 3^m / 3 := by
  obtain ⟨k, hk, hhigh⟩ := exists_highest_difference v w h
  exact balanced_fiber_card _ k (v k-w k) (sub_ne_zero.mpr hk)
    (fun u a => column_shift g v w k hhigh u a) s

theorem row_difference_balanced {m : ℕ} (g : Phases m) (u w : Vec m)
    (h : u ≠ w) (s : F3) :
    Fintype.card {v // kernel g u v - kernel g w v = s} = 3^m / 3 := by
  obtain ⟨k, hk, hlow⟩ := exists_lowest_difference u w h
  exact balanced_fiber_card _ k (u k-w k) (sub_ne_zero.mpr hk)
    (fun v a => row_shift g u w k hlow v a) s

end Campaign.TriangularHamming
