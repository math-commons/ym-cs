import WOffsetSpeed
/-! Uniform estimates in a physical neighborhood of a separated pair. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ s t r₀ c : ℝ}
    {X Y : ℕ → ℕ} {u d f : ℕ → ℤ} {v w : ∀ i, Plane.Base (M i)} {R : ℕ → ℤ}
variable (D : Setting M b₀ k X Y θ α γ) {P : StripFrame}
    (pos : 0 < c)
    (room : ∀ᶠ i in atTop, c*span M i ≤ (R i:ℝ) ∧ TimeRoom (M i) (R i) (u i) ∧
      StripFrame.Room P (M i) (X i) (Y i) (R i) (d i))
    (l : Near (span M) atTop d s) (m : Near (span M) atTop f r₀) (h : Near (span M) atTop u t)

include D pos room l m in
lemma Setting.space_price (e : |r₀-s| < c) (v : ∀ i, Plane.Base (M i)) :
    ∀ᶠ i in atTop, ‖ratio M b₀ k X Y u i (P.offset (v i) (f i)) -
      ratio M b₀ k X Y u i (P.offset (v i) (d i))‖ ≤
      holderCost θ c * (travel M f d c i) ^ exponent θ := by
  filter_upwards [room,travel_short l m e,priced_later D.A,priced_later D.B] with i r y a b
  have step : |f i-d i| ≤ R i := by exact_mod_cast y.trans r.1
  have q := spatial_holder a b r.2.1 pos r.1 (v i) step a.cool.power.le D.subcritical r.2.2
  rw [add_sub_cancel] at q
  have hi : (0:ℝ) < span M i := by exact_mod_cast (M i 2).pos
  have hr := (mul_pos pos hi).trans_le r.1
  refine q.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ ?_)
    (holderCost_pos pos D.subcritical).le)
  · exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos pos hi) r.1
  · have := a.cool.power
    unfold exponent
    positivity

include D pos room h m in
lemma Setting.time_price (e : |r₀-t| < c) (v : ∀ i, Plane.Base (M i)) :
    ∀ᶠ i in atTop, ‖ratio M b₀ k X Y u i (v i) - ratio M b₀ k X Y f i (v i)‖ ≤
      4*modulus θ c * travel M f u c i := by
  filter_upwards [room,travel_short h m e,priced_later D.A,priced_later D.B] with i r y a b
  have step : |f i-u i| ≤ R i := by exact_mod_cast y.trans r.1
  have q := time_lipschitz a b r.2.1 pos r.1 (v i) step
  rw [add_sub_cancel] at q
  have g : (0:ℝ) < span M i := by exact_mod_cast (M i 2).pos
  exact q.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos pos g) r.1)
    (mul_nonneg (by norm_num) (modulus_pos pos).le))

#print axioms Setting.space_price
#print axioms Setting.time_price

end YMCS.Torus.WilsonLoop.Time.Separation
