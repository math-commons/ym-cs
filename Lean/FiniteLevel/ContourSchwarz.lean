import Mathlib.Analysis.Complex.Schwarz
/-!
# A quadratic bound for the even part of the compact fluctuation logarithm
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open Metric Complex
open scoped Topology
variable {R B : ℝ} {F : ℂ → ℂ}

theorem second (hR : 1 < R) (h : DifferentiableOn ℂ F (ball 0 R))
    (b : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ B) :
    ‖F I + F (-I) - (F 0 + F 0)‖ ≤ 4*B * (1/R)^2 := by
  let g (z : ℂ) := F z + F (-z)
  have hr : 0 < R := zero_lt_one.trans hR
  have z0 : (0:ℂ) ∈ ball 0 R := mem_ball_self hr
  have n : Set.MapsTo (fun z : ℂ => -z) (ball 0 R) (ball 0 R) := by
    intro z hz
    simpa [mem_ball] using hz
  have d : DifferentiableOn ℂ g (ball 0 R) :=
    h.add (h.comp (differentiableOn_id.neg) n)
  have gd : HasDerivAt g 0 0 := by
    have f0 := (h.differentiableAt (isOpen_ball.mem_nhds z0)).hasDerivAt
    have fn : HasDerivAt F (deriv F 0) (-(0:ℂ)) := by simpa using f0
    simpa using! (f0.add (fn.comp (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg))
  have bg (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : ‖g z‖ ≤ B+B :=
    (norm_add_le _ _).trans (add_le_add (b z hz) (b _ (n hz)))
  have map : Set.MapsTo g (ball 0 R) (closedBall (g 0) (4*B)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (bg z hz) (bg _ z0)).trans_eq (by ring))
  have hi : I ∈ ball (0:ℂ) R := by simpa [mem_ball] using hR
  have a := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1)
    d map (by simpa using gd.isLittleO.norm_right) hi
  simpa [dist_eq_norm,g] using a

theorem price (hR : 1 < R) (h : DifferentiableOn ℂ F (ball 0 R))
    (b : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ B) (sym : (F (-I)).re = (F I).re) :
    (F 0).re ≤ (F I).re + 2*B * (1/R)^2 := by
  have a := (abs_re_le_norm _).trans (second hR h b)
  simp only [sub_re,add_re,sym] at a
  linarith only [(abs_le.mp a).1]

#print axioms second
#print axioms price

end YMCS.Contour
