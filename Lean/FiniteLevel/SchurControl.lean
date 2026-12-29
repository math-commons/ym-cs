import SchurMarginal
/-!
# Terminal curvature moments bounded independently of the number of prior blocks
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.FourierMinimum
variable {M : Shape} {β : ℝ} {C : Schur.Cov M}
open ProbabilityTheory MeasureTheory

variable {τ : ℝ} (r : Schur.Orbit τ M β C) (ht : 0 < τ)

def curvatureEnergy (x : Fields M) := ∑ i, Schur.faces (angle x i)

theorem curvature_nonneg (x : Fields M) : 0 ≤ curvatureEnergy x := by
  exact sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (by norm_num)

include r ht in
theorem orbit_control (x : Fields M) :
    (Schur.floorMetric τ * β) * curvatureEnergy x ≤ metric β C x x := by
  rw [metric_self (Schur.history (r.history ht)).2.1,curvatureEnergy,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact (r.wilson ht (angle x i)).1

include r ht in
theorem terminal_control (z : Terminal β C) :
    (Schur.floorMetric τ * β) * curvatureEnergy (terminal β C z) ≤ ‖z‖^2 := by
  have h := orbit_control r ht (terminal β C z)
  rwa [terminal_iso (Schur.history (r.history ht)).2.1,real_inner_self_eq_norm_sq] at h

include r ht in
theorem terminal_moment (n : ℕ) :
    (∫ z : Terminal β C, ((Schur.floorMetric τ * β) *
      curvatureEnergy (terminal β C z))^n ∂stdGaussian (Terminal β C)) ≤
        ∫ z, ‖z‖^(2*n) ∂stdGaussian (Ambient M) := by
  have u := mul_pos (Schur.floor_pos ht) (Schur.history (r.history ht)).1
  refine le_trans ?_ (subspace_moment (Terminal β C) (2*n))
  refine integral_mono_of_nonneg ?_ (std_integrable (E:=↥(Terminal β C)) (2*n)) ?_
  · exact ae_of_all _ fun z => pow_nonneg (mul_nonneg u.le (curvature_nonneg _)) _
  exact ae_of_all _ fun z => (pow_le_pow_left₀ (mul_nonneg u.le (curvature_nonneg _))
    (terminal_control r ht z) n).trans_eq (pow_mul _ _ _).symm

#print axioms curvature_nonneg
#print axioms orbit_control
#print axioms terminal_control
#print axioms terminal_moment

end YMCS.Curvature.Block
