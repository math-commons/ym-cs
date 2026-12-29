import WilsonSpaceOrbits
/-!
# The vector Cauchy formula for every compact disk in the half strip
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

variable [CompleteSpace E]

open Metric
open scoped Real NNReal ENNReal
variable {z w : ℂ} {R : ℝ}


lemma inner_circle (x : E) {F : ℂ → E} (h : CircleIntegrable F z R) :
    ⟪x,∮ a in C(z,R), F a⟫_ℂ = ∮ a in C(z,R), ⟪x,F a⟫_ℂ := by
  have a := (innerSL ℂ x).intervalIntegral_comp_comm ((circleIntegrable_iff R).mp h)
  simp only [map_smul,innerSL_apply_apply] at a
  exact a.symm

include u in
theorem Represents.cauchy (p : ℕ) (d : closedBall z R ⊆ zone) (b : w ∈ ball z R) :
    (2 * π * Complex.I : ℂ)⁻¹ •
      (∮ a in C(z,R), (a-w)⁻¹ • state φ p a) = state φ p w := by
  have r : 0 < R := (dist_nonneg (x:=w) (y:=z)).trans_lt b
  have m : ContinuousOn (fun a => (a-w)⁻¹ • state φ p a) (sphere z R) := by
    have y : ContinuousOn (state φ p) (sphere z R) :=
      fun _ h => (u.continuous_state p (d (sphere_subset_closedBall h))).continuousWithinAt
    refine ((continuousOn_id.sub continuousOn_const).inv₀ ?_).smul y
    intro x h
    exact sub_ne_zero.mpr (ne_of_mem_of_not_mem h (by
      rw [mem_sphere]; exact (mem_ball.mp b).ne))
  apply ext_inner_left ℂ
  intro x
  rw [inner_smul_right,inner_circle _ (m.circleIntegrable r.le)]
  simp_rw [inner_smul_right]
  have h := ((u.weak p x).differentiableOn.mono (closure_ball_subset_closedBall.trans d)).diffContOnCl
  exact h.two_pi_i_inv_smul_circleIntegral_sub_inv_smul b

#print axioms inner_circle
#print axioms Represents.cauchy
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
