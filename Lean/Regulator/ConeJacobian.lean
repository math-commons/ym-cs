import RadialTangent
import Mathlib.MeasureTheory.Function.Jacobian
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section


theorem cone_diff {p : Four} (pr : 0 < p.1) (h : Real.sinc ‖p.2‖ ≠ 0) :
    HasFDerivAt cone (coneMap p.1 p.2).toContinuousLinearMap p := by
  obtain ⟨A,d,e⟩ := radial_diff p.2
  have u := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul (d.comp p hasFDerivAt_snd)
  apply HasFDerivAt.congr_fderiv u
  apply ContinuousLinearMap.ext
  intro z
  change p.1 • A z.2 + z.1 • radial p.2 = coneMap p.1 p.2 z
  rw [e,cone_apply pr h]
  simp only [radial,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,smul_add,smul_smul,add_smul,
    mul_assoc]
  apply Prod.ext
  · simp only; ring
  · simp only; abel

theorem cone_cont : Continuous cone :=
  continuous_fst.smul ((continuous_iff_continuousAt.mpr fun x =>
    (radial_diff x).choose_spec.1.continuousAt).comp continuous_snd)

end
end YMCS.Torus.Vacuum.Angular
