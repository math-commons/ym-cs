import FluxSymbol

/-!
# Exact curl factorization of the real stationary force
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Flux
open Torus Torus.Cells Torus.Prediction Finset
open scoped Classical
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
variable {M : Shape} {l : ℕ+} {τ β r c b D γ J : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F}

open Schur.Window FourierMinimum Stokes

lemma pair_modes (f : Mode M → ℂ) (v : Site M → ℂ) :
    ∑ z, rowCoef z f * v z = ∑ q, f q * ((∑ z, q (-z) * v z)/(Fintype.card (Site M):ℂ)) := by
  simp only [rowCoef,div_mul_eq_mul_div,sum_mul,← sum_div,← mul_div_assoc,mul_sum]
  rw [sum_comm]
  exact congrArg (· / (Fintype.card (Site M):ℂ))
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

lemma mode_curl (q : Mode M) (u : Angle M) (b i : Axis) :
    (∑ z, q (-z) * TreeQuotient.curl (Prediction.d M) u z b i) /
        (Fintype.card (Site M):ℂ) = wedge (Schur.k q) (coeff u q) b i := by
  simp only [wedge,Schur.k,diffSymbol,coeff,TreeQuotient.curl,mul_sub,mul_add,
    sum_sub_distrib,sum_add_distrib]
  rw [Cells.translated (fun x => u x i),Cells.translated (fun x => u x b)]
  ring

theorem factor_force (D : Schur.Cov M) (u : Angle M) (i : Axis) :
    ∑ h, ∑ z, Schur.Window.kernel D z i h * u z h =
      ∑ b, ∑ z, coefficients D z i b * TreeQuotient.curl (Prediction.d M) u z b i := by
  simp only [Schur.Window.kernel,coefficients,pair_modes,mode_curl]
  rw [sum_comm,sum_comm (s := (univ : Finset Axis))]
  refine sum_congr rfl fun q _ => ?_
  exact mat_apply D q i (coeff u q)

theorem linear_force (D : Schur.Cov M) (y : Site M) (i e : Axis) :
    Axial.actionRow D y i e = ∑ b, ∑ z, (coefficients D z i b).re •
      incidence (((y+z,b),e),i) := by
  funext v
  let u : Angle M := fun z j => (probe v e (y+z) j : ℂ)
  have a (z : Site M) (b : Axis) : TreeQuotient.curl (Prediction.d M) u z b i =
      (incidence (((y+z,b),e),i) v : ℂ) := by
    rw [← probe_curl]
    simp only [TreeQuotient.curl,u,Ward.Path.curl,← add_assoc,Complex.ofReal_sub,Complex.ofReal_add]
  have t := congrArg Complex.re (factor_force D u i)
  simp only [a,Complex.re_sum,u,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at t
  change drift D ((y,i),e) v = _
  rw [← probe_force]
  simpa only [Stokes.force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using t

#print axioms pair_modes
#print axioms mode_curl
#print axioms factor_force
#print axioms linear_force

end YMCS.Descent.Flux
