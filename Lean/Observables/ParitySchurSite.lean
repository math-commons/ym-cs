import ParitySchurList
import ParityStateScale
/-!
# Identification of the microscopic frame of a complete signed clover history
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
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
namespace Linked
variable (t : Linked r X ρ initial h)

lemma grid_before (i : Fin (h.n+1)) :
    (t.frame i).grid = (h.path i).grid := by
  rw [← t.before i,h.input i]
  exact (t.edge i).apply (t.same i) (fun u _ => (t.edge i).first.grid = Cells.fine u.l u.M) rfl

theorem origin_grid : (t.frame 0).grid = s.grid :=
  (t.grid_before 0).trans (congrArg Sample.grid h.first)

#print axioms origin_grid
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible

namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)

def points := address (t.frame 0).grid (sites L (fraction (separationIndex v l u))).2

theorem points_eq :
    HEq (A.points t) (obs (separationIndex v l u) (meshIndex l w) hL).node := by
  have q : (t.frame 0).grid =
      (grid (separationIndex v l u) (meshIndex l w) hL).sides := t.origin_grid
  exact HEq.trans
    (show HEq (A.points t)
      (address (grid (separationIndex v l u) (meshIndex l w) hL).sides
        (sites L (fraction (separationIndex v l u))).2) from by
      unfold points; rw [q])
    (heq_of_eq (positions _ _ _))

theorem scale_eq :
    (t.frame 0).scale = beta g (grid (separationIndex v l u) (meshIndex l w) hL).a := by
  rw [t.scale 0 (by omega),Nat.sub_zero,A.length,A.endpt]
  change _ = 4 / (L / (count (separationIndex v l u) (meshIndex l w):ℝ) * g)
  rw [mesh_count,Nat.cast_mul,Nat.cast_pow]
  unfold stop
  rw [div_mul_eq_div_div,div_div_eq_mul_div,div_div_eq_mul_div]
  ring

#print axioms points_eq
#print axioms scale_eq
end Aligned
end YMCS.Torus.ParityClover.Grid
end
