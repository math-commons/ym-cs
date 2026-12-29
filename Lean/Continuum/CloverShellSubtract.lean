import CloverShellSparse
/-! Remove the constant component of the normalized determinant before applying the translation bound. -/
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

lemma weight_power (g : 0 ≤ β) (k : ℤ) (N : Shape) :
    power β (weight N β k) = ratio N β k ^ 2 := by
  simpa only [massAt,marginal,relax_empty] using mass_start g N k

lemma weight_residual (g : 0 ≤ β) (k : ℤ) (N : Shape) :
    power β (fun U : Field N => weight N β k U - 1) = ratio N β k ^ 2 - 1 := by
  let z : Field N → ℂ := fun _ => 1
  have b : Continuous z := continuous_const
  have c := weight_cont N β k
  have x : pairing β (weight N β k) z = 1 := by
    simp only [pairing,z,map_one,mul_one,mean_weight g]
  have y : pairing β z (weight N β k) = 1 := by rw [← pairing_star,x,map_one]
  have t : pairing β z z = 1 := by simp only [pairing,z,map_one,mul_one,avg_const (z_ne N 0 g)]
  have l : Continuous (fun U => weight N β k U - z U) := c.sub b
  change power β (fun U => weight N β k U - z U) = _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,Complex.ofReal_one,← weight_power g,← pairing_power g,← pairing_power g,
    pairing_left β c b l,pairing_right β c b c,pairing_right β c b b,x,y,t,sub_self,sub_zero]

theorem signed_residual (g : 0 ≤ β) (k : ℤ) (b : Continuous f) (t : expectation β 0 f = 0) :
    ‖expectation β k f‖^2 ≤ (ratio N β k ^ 2 - 1) * power β f := by
  have u := Replicas.schwarz β (f:=fun U => weight N β k U - 1)
    ((weight_cont N β k).sub continuous_const) b
  rw [weight_residual g] at u
  simp only [sub_mul,one_mul] at u
  rw [avg_sub (f:=fun U => weight N β k U * f U) ((weight_cont N β k).mul b) b,
    t,sub_zero,← signed g] at u
  simpa only [sub_mul,one_mul] using u

end YMCS.Marked.Shell
end
