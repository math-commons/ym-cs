import JetStationaryPush
/-!
# The stationary reference remains real and admissible along the history
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)
variable (x : Reference d.frame)

def nextReference (v : w.Follows d e) : Reference e.frame where
  φ := w.reference d x
  regular i := extend_valid ((w.price d x i).here (r.threshold_floor.trans w.floor))
    (w.compatible d x i)
  re i U := by
    change (extendPatch p _ U).im = 0
    unfold extendPatch
    split
    · exact x.re i _
    rfl
  size i := by
    refine (w.price d x i).agree 0 ?_
    intro U a
    rw [sub_zero]
    exact extend_on (w.compatible d x i) a
  error := w.stationary_error d e x v

#print axioms nextReference
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
