import SignedFiveExactCount
import SignedFiveDriveIntegral
/-! Separate the explicit physical scaling from the signed thermal change. -/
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


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

def diagShift (k : ℤ) (q : Mesh 1) :=
  microScale (beta 1 q.a) * ∫ b in hubBeta q..beta 1 q.a, diffDrive k q b

def wordShift (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :=
  microScale (beta 1 o.grid.a)^n * ∫ b in hubBeta o.grid..beta 1 o.grid.a,
    polyDrive k o.node p univ (fun _ => 1) b

theorem diag_shift (k : ℤ) (q : Mesh 1) :
    oneDiag k 0 q = moveFactor q 1 * oneDiag k 0 (hubGrid q) + diagShift k q := by
  rw [diagShift,diag_integral k q (cell_pos (hub_in q)) (cell_pos (cell_in q)),
    diag_read,diag_read,hub_beta]
  have a := move_scale q 1
  simp only [pow_one] at a
  change microScale _ * diffMean k q _ = moveFactor q 1 *
    (microScale (hubBeta q) * diffMean k q (hubBeta q)) + _
  rw [← mul_assoc,a]
  ring

theorem word_shift (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :
    localRead k p o = moveFactor o.grid n * localRead k p (hubObs o) + wordShift k p o := by
  rw [wordShift,poly_integral k o.node p (cell_pos (hub_in _)) (cell_pos (cell_in _)),
    curve_read,curve_read,show (hubObs o).grid = hubGrid o.grid from rfl,hub_beta,
    wordCurve,wordCurve,← mul_assoc,move_scale]
  change microScale _ ^ n * polyWord k o.node p univ (fun _ => 1) (beta 1 o.grid.a) =
    microScale _ ^ n * polyWord k o.node p univ (fun _ => 1) (hubBeta o.grid) + _
  ring

end YMCS.Marked.Shell.LocalPhase
end
