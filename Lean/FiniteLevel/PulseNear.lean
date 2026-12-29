import PulseSignal
/-!
# Normalized response near the central frequencies
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

open Vacuum.Forest
variable (x : Base N) {c D : ℝ}

lemma shift_bound (d : EvenBox N) (p : 0 < β) (k : ℕ) (r : ℝ)
    (h : 4*(k:ℝ)^2*r^2 ≤ β) :
    ‖shifted e β k x (tune β r) * profile β r - Z N β k * profile β r‖ ≤
      (4*(k:ℝ)^2*r^2 / β) * ‖Z N β k‖ := by
  have y := tuned_norm p r k
  have u : 2*k*‖(tune β r:ℂ)‖ ≤ 1 := by
    have v := y.trans ((div_le_one p).mpr h)
    nlinarith only [v,sq_nonneg (2*k*‖(tune β r:ℂ)‖ - 1)]
  rw [← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (profile_le p r)).trans
    ((quadratic e (no_self d) p.le k x u).trans (mul_le_mul_of_nonneg_right y (norm_nonneg _)))

lemma near (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (r : ℝ) (h : 4*(k:ℝ)^2*r^2 ≤ β) :
    ‖signal e x β k r - profile β r‖ ≤ (4*Real.exp c + 4*(k:ℝ)^2) * r^2 / β := by
  have y : 0 < β := by linarith
  have z : 0 < ‖Z N β k‖ := (Real.exp_pos _).trans_le
    (Mirror.signed_tree d p (by linarith) _)
  rw [signal,div_sub' (norm_pos_iff.mp z),norm_div,div_le_iff₀ z]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (shifted e β k x (tune β r) * profile β r) _).trans ?_
  exact (add_le_add (unweight e x d p b w r) (shift_bound e x d y k r h)).trans_eq (by ring)

#print axioms shift_bound
#print axioms near

end Pulse
end YMCS.Torus.WilsonLoop.Time
