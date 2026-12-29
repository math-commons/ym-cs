import SignedFiveCubeLog
/-! A single two-cube comparison implies the initial rank-one window. -/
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

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
variable {D : Five.Box}

lemma cube_loss (w : Five.Trace D) (a : x ∈ Five.band) (b : y ∈ Five.band) :
    Five.Exterior.loss D 1 x y ≤ 4 * cubeCost D := by
  have f := w.curved.residual (cubePlane D)
  have h := f.cap (cube_corners w) Five.b1 a b
  have g := f.slice (cube_corners w) a b
  simp only [Five.residual,cubePlane,Five.Plane.eval,zero_mul,zero_add] at h g
  simp only [cubeCost,Five.Exterior.loss,Five.Exterior.miss,mul_one]
  linarith only [h,g,Real.add_one_le_exp (D 2 x y - 2*D 1 x y)]

theorem cube_control (w : Five.Trace D) (h : cubeCost D ≤ 1/1600) :
    Five.Exterior.control D 1 3 (Five.Exterior.budget Five.Exterior.rate 1) := by
  rw [unit_budget]
  exact fun _ i _ j => (cube_loss w i j).trans (by linarith)

end YMCS.Marked.Shell.LocalPhase
end
