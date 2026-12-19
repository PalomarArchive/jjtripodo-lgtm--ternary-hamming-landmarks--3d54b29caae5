module
public import GaussianScalar
@[expose] public section

namespace Campaign.GaussianBudget

theorem convex_support_real (f : ℝ → ℝ) (hc : ConvexOn ℝ Set.univ f)
    (x y p : ℝ) (hd : HasDerivAt f p x) : f x+p*(y-x)≤f y := by
  rcases lt_trichotomy x y with h | h | h
  · have hb := hc.le_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) h hd
    rw [slope_def_field] at hb
    have hh := (le_div_iff₀ (sub_pos.mpr h)).mp hb
    linarith
  · subst y; simp
  · have hb := hc.slope_le_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) h hd
    rw [slope_def_field] at hb
    have hh := (div_le_iff₀ (sub_pos.mpr h)).mp hb
    nlinarith

theorem gaussian_signed_quadratic_convex (b e : ℝ) (hb : 0≤b) (he : e=1 ∨ e = -1) :
    ConvexOn ℝ Set.univ (fun x => e*gaussian b x+b*x^2) := by
  have hd (x : ℝ) : HasDerivAt (fun x => e*gaussian b x+b*x^2) (e*gaussianD b x+2*b*x) x := by
    have h := ((hasDerivAt_gaussian b x).const_mul e).add (((hasDerivAt_id x).pow 2).const_mul b)
    convert h using 1 <;> first | rfl | (dsimp; ring)
  have hdd (x : ℝ) : HasDerivAt (fun x => e*gaussianD b x+2*b*x) (e*gaussianDD b x+2*b) x := by
    convert ((hasDerivAt_gaussianD b x).const_mul e).add ((hasDerivAt_id x).const_mul (2*b)) using 1 <;> first | rfl | simp
  apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => (hdd x).hasDerivWithinAt)
  intro x _
  have h := abs_le.mp (abs_gaussianDD_le b x hb)
  rcases he with rfl | rfl <;> nlinarith

/-- Global scalar Taylor remainder for the literal Gaussian, derived from its two derivatives. -/
theorem gaussian_taylor (b x y : ℝ) (hb : 0≤b) :
    |gaussian b y-gaussian b x-gaussianD b x*(y-x)| ≤ b*(y-x)^2 := by
  have hd (e : ℝ) : HasDerivAt (fun x => e*gaussian b x+b*x^2) (e*gaussianD b x+2*b*x) x := by
    have h := ((hasDerivAt_gaussian b x).const_mul e).add (((hasDerivAt_id x).pow 2).const_mul b)
    convert h using 1 <;> first | rfl | (dsimp; ring)
  have hp := convex_support_real _ (gaussian_signed_quadratic_convex b 1 hb (Or.inl rfl)) x y _ (hd 1)
  have hn := convex_support_real _ (gaussian_signed_quadratic_convex b (-1) hb (Or.inr rfl)) x y _ (hd (-1))
  apply abs_le.mpr
  constructor <;> nlinarith

end Campaign.GaussianBudget
