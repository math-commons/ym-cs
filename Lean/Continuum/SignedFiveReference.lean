import SignedFiveFrozen
/-! Use the kernel at a reference field to integrate a single common noise variable. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}

def noise (l : ℕ+) (V : Field M) := V * (Vacuum.predict l M 1)⁻¹
def weightAt (l : ℕ+) (s : ℝ) (V : Field M) := kernel l M s 1 V

lemma noise_meas (l : ℕ+) (M : Shape) : Measurable (noise (M:=M) l) :=
  measurable_id.mul measurable_const

lemma weight_int (l : ℕ+) (s : ℝ) (M : Shape) : Integrable (weightAt (M:=M) l s) (prior M) :=
  int_real (((cont_std s).comp (continuous_id.mul continuous_const)).div_const _)

lemma weight_nn (l : ℕ+) (s : ℝ) (V : Field M) : 0 ≤ weightAt l s V :=
  Cut.kernel_nn _ _ _

lemma weight_mass (l : ℕ+) (s : ℝ) (M : Shape) :
    ∫ V : Field M, weightAt l s V ∂prior M = 1 := kernel_mass s (l:=l) 1

lemma common_noise (l : ℕ+) (p : 0 ≤ s) (f : Comparison.Test M) (U : Field (Cells.fine l M)) :
    ((pulled l p f).w U : ℂ) =
      ∫ V, (weightAt l s V:ℂ) * frozen l (noise l V) f U ∂prior M := by
  letI := right_haar
  have h : MeasurePreserving (noise l) (prior M) (prior M) := by
    unfold prior noise
    exact measurePreserving_mul_right _ _
  let Y := Vacuum.predict l M U
  have a : Measurable (fun W : Field M =>
      std s W / normal s ^ Fintype.card (Site M × Axis) * f.w (W*Y)) :=
    ((cont_std s).measurable.div_const _).mul
      (f.meas.comp (measurable_id.mul measurable_const))
  rw [shifted_kernel]
  conv_lhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable a.aestronglyMeasurable,← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,weightAt,kernel,frozen,noise,Y]

end YMCS.Marked.Shell.LocalPhase
end
