import PulseReblock
/-!
# The polynomial cutoff can be removed at one temporal link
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

def change (β : ℝ) (x : Base N) (z : ℂ) (b : Sample N) :=
  ∏ i, Complex.exp (β * (Charge.spot e x z b 0 i - Charge.spot e x 0 b 0 i))

lemma ratio_limit (β : ℝ) (x : Base N) (z : ℂ) (b : Sample N) :
    Tendsto (fun j => block e β j x z b / interaction e β j x 0 b)
      atTop (𝓝 (change e β x z b)) := by
  have h : change e β x z b = ∏ t, ∏ i, Complex.exp (β *
      (Charge.spot e x (timed t z) b t i - Charge.spot e x 0 b t i)) := by
    rw [prod_eq_single 0]
    · simp [change,timed]
    · intro t _ a
      simp [timed,a]
    · simp
  simp only [block,interaction,h,← prod_div_distrib]
  refine tendsto_finsetProd _ fun t _ => tendsto_finsetProd _ fun i _ => ?_
  have v := (poly_limit β (Charge.spot e x (timed t z) b t i)).div
    (poly_limit β (Charge.spot e x 0 b t i)) (Complex.exp_ne_zero _)
  rw [faceExp,faceExp,← Complex.exp_sub,← mul_sub,sub_sub_sub_cancel_right] at v
  exact v

lemma pointwise (d : NoSelf N) (p : 0 ≤ β) (k : ℕ) (x : Base N) (z : ℂ) (b : Sample N) :
    Tendsto (fun j => perturbed e β j k x z b) atTop
      (𝓝 (change e β x z b * density β k b.1)) := by
  have u : Tendsto (fun j => Plane.charge β j k b.1) atTop (𝓝 (density β k b.1)) := by
    simp only [density,determinant,Int.natAbs_natCast,Plane.charge]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (polynomial_limit β b.1)).mul_const _
  refine ((ratio_limit e β x z b).mul u).congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  have a := localize_zero e d β j k (fun _ => 1) x b
  simp only [localize,one_mul] at a
  rw [← a,perturbed]
  have q := interaction_ne e d p j x b
  field_simp

#print axioms ratio_limit
#print axioms pointwise

end Pulse
end YMCS.Torus.WilsonLoop.Time
