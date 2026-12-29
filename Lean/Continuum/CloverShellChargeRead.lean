import CloverShellBoxMin
import MassSignedCut
/-! Marked trace for a single determinant power. The real test is multiplied into the complex charge without any conjugate copy. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical MatrixOrder ComplexOrder
open Matrix Torus.Bridge Torus.Bridge.Plane Torus.Bridge.Chart Torus.Bridge.Strip
open Torus.Vacuum Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open YMCS.StripPrice YMCS.StripPrice.Cut
namespace Unpaired
variable {i r j l s m d b : ℕ} {f : Probe}
variable {I J : Type} [Fintype I] [Fintype J]

def rawZ (β : ℝ) (l j : ℕ) (N : Shape) (f : Probe) :=
  ∫ U : Field N, Plane.charge β j l U * (f.f (input U) : ℂ) ∂prior N

lemma raw_empty (p : 0 ≤ β) (l j : ℕ) (N : Shape) :
    rawZ β l j N .empty = (Chart.signedSum β l j N : ℂ) := by
  obtain ⟨z,h,_⟩ := trace_lower p j l N
  change (∫ U : Field N, Plane.charge β j l U * ((1:ℝ):ℂ) ∂prior N) = _
  simp only [Chart.signedSum,h,Complex.ofReal_re,Complex.ofReal_one,mul_one]

variable {F : AllMat (Row N) → WilsonSlice.Mat J}

theorem read_signed (e : (N 2).val = n+1) (p : 0 ≤ β) (j : ℕ)
    (h : Amplifies (fun z => z^l) F) (f : Probe) (g : Ribbon N n → ℝ)
    (q : ∀ U, g (slices e U) = f.f (input U)) :
    (∫ a, g a • (Plane.model p j h).walk a.1 a.2 ∂law N n) = rawZ β l j N f := by
  have t : MeasurePreserving (grouping e) (prior N) (law N n) := split_law e
  rw [rawZ,← t.integral_comp']
  refine integral_congr_ae (.of_forall fun U => ?_)
  change g (slices e U) • (Plane.model p j h).walk (links e U) (line e U) = _
  rw [q,charged_identity,Complex.real_smul,mul_comm]

end Unpaired

end YMCS.Marked.Shell
end
