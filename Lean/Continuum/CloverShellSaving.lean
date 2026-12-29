import CloverShellSubtract
/-! A signed projection error gains the square root of the number of essentially disjoint translates. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}

lemma residual_mean (c : Projects S β f h) :
    expectation β 0 (fun U => f U-h U) = 0 := by
  have q := c.test (fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [mul_one] at q
  rw [avg_sub c.src c.dst,q,sub_self]

theorem saving (g : 0 ≤ β) (k : ℤ) (c : Projects S β f h) {A : Finset (Site N)}
    (hA : Few S A (fun U => f U-h U)) :
    Fintype.card (Site N) * ‖expectation β k f - expectation β k h‖^2 ≤
      (ratio N β k ^ 2 - 1) * (A.card * power β f) := by
  let d := fun U => f U-h U
  have b : Continuous d := c.src.sub c.dst
  have z : expectation β 0 (orbitSum d) = 0 := by rw [orbit_avg β 0 b,residual_mean c,mul_zero]
  have v : 0 ≤ ratio N β k ^ 2 - 1 := by
    rw [← weight_residual g]
    exact power_nn _ _
  have t := (signed_residual g k (orbit_cont b) z).trans
    (mul_le_mul_of_nonneg_left (sparse g c hA) v)
  rw [orbit_avg β k b,norm_mul,mul_pow,Complex.norm_natCast,
    show expectation β k d = _ from avg_sub c.src c.dst β k] at t
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Site N):ℝ) by positivity)
  rw [← mul_assoc,← sq,mul_left_comm _ (ratio N β k ^ 2 - 1)]
  exact t

end YMCS.Marked.Shell
end
