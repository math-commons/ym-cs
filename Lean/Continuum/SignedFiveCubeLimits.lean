import SignedFiveCubeGap
/-! Limit of the two-cube log ratio. No additive renormalization is needed. -/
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
theorem raw_cube (h : 0 < s) (c : Candidate 1 k P) :
    Tendsto (fun q => cubeCost (Five.raw 1 k q)) (Five.base 1 s)
      (𝓝 (cubeCost (Five.box P s))) := by
  have val {t : ℝ} (a : 0 < t) (e : Five.lines t t t) :
      Tendsto (fun q => Five.measured 1 k Five.enlarge q t t t) (Five.base 1 s)
        (𝓝 (Five.box (relative P 1) s t t t)) :=
    Five.mesh_log one_pos c one_pos
      (cell_live (mul_pos a h) (mul_pos a h) (mul_pos a h)) (e.follow 1 s)
  have d := ((val one_pos Five.pt111).const_mul 8).sub (val (by norm_num) Five.pt222)
  rw [← cube_cancel P s (-(P (refPeriod 1)/1^3))]
  refine d.congr fun q => ?_
  rw [Five.pt111.read one_pos k q,Five.pt222.read one_pos k q,cubeCost]
  ring

theorem Reliable.cube_limits (a : Reliable k R) (h : 0 < s) (c : Candidate 1 k P) :
    Tendsto (fun q => cubeCost (fiveAccepted k R q)) (Five.base 1 s)
      (𝓝 (cubeCost (Five.box P s))) := by
  have d := (((a.five_log h Five.pt111).const_mul 8).sub
    (a.five_log h Five.pt222)).add (raw_cube h c)
  rw [mul_zero,sub_zero,zero_add] at d
  refine d.congr fun q => ?_
  unfold cubeCost
  ring

end YMCS.Marked.Shell.LocalPhase
end
