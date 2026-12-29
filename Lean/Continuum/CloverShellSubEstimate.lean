import CloverShellSubMass
/-! The bound after restricting both the set of translates and the observed part of the determinant. -/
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
variable {A D₀ : Finset (Site N)}

lemma window_cancel (g : 0 ≤ β) (k : ℤ) (c : Projects S β f h) (w : A.Nonempty)
    (b : ‖expectation β k (windowSum A (fun U => f U-h U))‖^2 ≤
      C * ((A.card:ℝ) * (D₀.card * power β (fun U => f U-h U)))) :
    A.card * ‖expectation β k f - expectation β k h‖^2 ≤
      C * (D₀.card * (power β f - power β h)) := by
  rw [window_avg β k A (show Continuous (fun U => f U-h U) from c.src.sub c.dst),
    avg_sub c.src c.dst,norm_mul,Complex.norm_natCast,mul_pow,projection_power c g] at b
  have a : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr w
  apply le_of_mul_le_mul_left _ a
  rw [← mul_assoc,← sq,mul_left_comm _ C]
  exact b

theorem window_saving (g : 0 ≤ β) (k : ℤ) (c : Projects S β f h)
    (w : A.Nonempty) (d : Few S D₀ (fun U => f U-h U))
    (j : Detached T (windowSum A (fun U => f U-h U))) :
    A.card * ‖expectation β k f - expectation β k h‖^2 ≤
      (massAt T β k - 1) * (D₀.card * (power β f - power β h)) := by
  let l := fun U => f U-h U
  have b : Continuous l := c.src.sub c.dst
  have z : expectation β 0 (windowSum A l) = 0 := by
    rw [window_avg β 0 A b,residual_mean c,mul_zero]
  exact window_cancel g k c w ((window_residual g k (window_cont A b) z j).trans
    (mul_le_mul_of_nonneg_left (window_power g c d A) (sub_nonneg.mpr (mass_lower g k T))))

end YMCS.Marked.Shell
end
