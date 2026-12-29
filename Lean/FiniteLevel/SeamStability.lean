import SeamSpeed
/-!
# The spatial laws have a vanishing Lipschitz constant on every fixed tilt interval
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}
variable {I : Type} {lmt : Filter I} {W : I → Shape} {b g : I → ℝ} {L : Period}
variable {i : Axis} {z : ℂ} {d : ℕ}

theorem stability (q : Family lmt W b L) (k : ℤ) (i : Axis) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ j in lmt, ∀ x y : ℝ, |x| ≤ C → |y| ≤ C → ∀ F : Layer (W j) i,
      ‖expectation (tilt (W j) (b j) x) k F.fn - expectation (tilt (W j) (b j) y) k F.fn‖
        ≤ δ * |x-y| := by
  filter_upwards [speeds q k i p a] with j u x y v w F
  let g := fun t : ℝ => expectation (tilt (W j) (b j) t) k (spatial F)
  have h (t : ℝ) (e : t ∈ Set.Icc (-C) C) :
      HasDerivWithinAt g (velocity (b j) k (spatial F) t) (Set.Icc (-C) C) t :=
    (speed (spatial F) k (u t (abs_le.mpr e)).1).hasDerivWithinAt
  have z := (convex_Icc (-C) C).norm_image_sub_le_of_norm_hasDerivWithin_le h
    (fun t e => (u t (abs_le.mpr e)).2 F)
    (show y ∈ Set.Icc (-C) C from abs_le.mp w) (show x ∈ Set.Icc (-C) C from abs_le.mp v)
  rw [Real.norm_eq_abs] at z
  exact z

theorem displacement (q : Family lmt W b L) (k : ℤ) (i : Axis) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ j in lmt, ∀ x : ℝ, |x| ≤ C → ∀ F : Layer (W j) i,
      ‖expectation (tilt (W j) (b j) x) k F.fn - expectation (b j) k F.fn‖ < δ := by
  have h : 0 < C+1 := by linarith
  filter_upwards [stability q k i p (div_pos a h)] with j u x v F
  have t := u x 0 v (by simpa using p) F
  rw [show tilt (W j) (b j) 0 = b j by simp [tilt],sub_zero] at t
  exact t.trans_lt ((mul_lt_mul_of_pos_left (by linarith : |x| < C+1)
    (div_pos a h)).trans_eq (div_mul_cancel₀ δ h.ne'))

#print axioms stability
#print axioms displacement

end Seam

end YMCS.Marked.FiniteLevel.Flow
