module
public import CoordinateEnergy
public import PhysicalInterface
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Campaign.GaussianBudget
open scoped BigOperators
open Campaign.FiniteConcentration Campaign.TriangularHamming

noncomputable def actualD {l n : ℕ} {J : Type*} (g : Phases (l+n)) (columns : J → Vec (l+n))
    (offset : Vec l → J → F3) (sign : Vec l → J → ℝ)
    (r : RowIndex (l+n)) (c : (Vec l × J) × Fin 2) : ℝ :=
  blockD g columns offset sign r (c.1.1,(c.1.2,c.2))

theorem actualD_gram {l n : ℕ} {J : Type*} [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : Vec l → J → F3) (sign : Vec l → J → ℝ) (hsign : ∀ a j, sign a j^2=1)
    (c d : (Vec l × J) × Fin 2) :
    (∑ r : RowIndex (l+n), actualD g columns offset sign r c*actualD g columns offset sign r d)=
      if c=d then (3*(3:ℝ)^n)/2 else 0 := by
  rw [show (∑ r, actualD g columns offset sign r c*actualD g columns offset sign r d)=
    (∑ r, blockD g columns offset sign r (c.1.1,(c.1.2,c.2))*
      blockD g columns offset sign r (d.1.1,(d.1.2,d.2))) from rfl,
    block_gram g columns hinj offset sign hsign]
  simp only [Prod.mk.injEq]
  congr 1
  simp only [Prod.ext_iff]
  apply propext
  tauto

theorem phase_diameter_sq (a a' : F3) : (∑ t : Fin 2, (phaseVector a t-phaseVector a' t)^2)≤4 := by
  by_cases h : a=a'
  · subst a'; simp
  · exact (phase_distance_sq a a' h).le

noncomputable def actualGaussian {l n : ℕ} {J : Type*} [Fintype J]
    (g : Phases (l+n)) (columns : J → Vec (l+n))
    (offset : Vec l → J → F3) (sign : Vec l → J → ℝ) (T : RowIndex (l+n) → ℝ)
    (w : (Vec l × J) → F3) : ℝ :=
  phaseStatistic (actualD g columns offset sign) T phaseVector (100/Fintype.card J) w

/-- Exact 80400/(A*s) coordinate-minimum budget for the ACTUAL triangular block matrix.
The full Gram, phase diameter, Gaussian derivatives and Taylor budget are all derived. -/
theorem actual_triangular_energy {l n : ℕ} {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (g : Phases (l+n)) (columns : J → Vec (l+n))
    (hinj : Function.Injective (fun j => tail (columns j)))
    (offset : Vec l → J → F3) (sign : Vec l → J → ℝ) (hsign : ∀ a j, sign a j^2=1)
    (T : RowIndex (l+n) → ℝ) (w : (Vec l × J) → F3) :
    let F := actualGaussian g columns offset sign T
    (∑ i, (F w-blockMinimum F i w)^2) ≤ 80400/((3:ℝ)^l*Fintype.card J) := by
  have hg := gaussian_coordinate_energy (actualD g columns offset sign) T phaseVector phase_diameter_sq
    ((3*(3:ℝ)^n)/2) (100/Fintype.card J) (by positivity) (by positivity)
    (actualD_gram g columns hinj offset sign hsign) w
  have hcardR : (Fintype.card (RowIndex (l+n)) : ℝ)=3*(3:ℝ)^l*(3:ℝ)^n := by
    rw [row_index_card,pow_add]
    push_cast
    ring
  have hcardI : (Fintype.card (Vec l × J) : ℝ)=(3:ℝ)^l*Fintype.card J := by
    simp [Vec,Fintype.card_pi,ZMod.card]
  rw [hcardR,hcardI] at hg
  have hJ := ne_of_gt (card_pos_real J)
  have hl : (3:ℝ)^l≠0 := by positivity
  have hn : (3:ℝ)^n≠0 := by positivity
  have he : 8*((100/(Fintype.card J : ℝ))*((3*(3:ℝ)^n)/2)/(3*(3:ℝ)^l*(3:ℝ)^n))+
      32*((3:ℝ)^l*Fintype.card J)*((100/(Fintype.card J : ℝ))*((3*(3:ℝ)^n)/2)/(3*(3:ℝ)^l*(3:ℝ)^n))^2 =
      80400/((3:ℝ)^l*Fintype.card J) := by field_simp; ring
  rw [he] at hg
  exact hg

/-- The model is the original signed increment on every original physical row. -/
theorem actual_rowValue {l n : ℕ} {J : Type*} [Fintype J]
    (g : Phases (l+n)) (columns : J → Vec (l+n))
    (offset : Vec l → J → F3) (sign : Vec l → J → ℝ) (T : RowIndex (l+n) → ℝ)
    (w : (Vec l × J) → F3) (r : RowIndex (l+n)) :
    rowValue (actualD g columns offset sign) T phaseVector w r = T r+
      ∑ j, sign (head r.1) j * increment (r.2+offset (head r.1) j+kernel g r.1 (columns j)+w (head r.1,j)) := by
  classical
  simp only [rowValue,applyD,Fintype.sum_prod_type,actualD,blockD_actual]
  have hp (a : Vec l) (j : J) (t : Fin 2) :
      (if head r.1=a then sign a j*basis t (r.2+offset a j+kernel g r.1 (columns j)) else 0)*phaseVector (w (a,j)) t =
      if a=head r.1 then sign a j*basis t (r.2+offset a j+kernel g r.1 (columns j))*phaseVector (w (a,j)) t else 0 := by
    by_cases h : a=head r.1 <;> simp [h,Ne.symm]
  simp_rw [hp]
  have ha (a : Vec l) : (∑ j : J, ∑ t : Fin 2,
      if a=head r.1 then sign a j*basis t (r.2+offset a j+kernel g r.1 (columns j))*phaseVector (w (a,j)) t else 0) =
      if a=head r.1 then ∑ j : J, ∑ t : Fin 2,
        sign a j*basis t (r.2+offset a j+kernel g r.1 (columns j))*phaseVector (w (a,j)) t else 0 := by
    by_cases h : a=head r.1 <;> simp [h]
  simp_rw [ha]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [ternary_addition,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

end Campaign.GaussianBudget
