import LoopMarkedShared
/-!
# The actual stationary response is scalar on color

Move one color to the first coordinate, then compare the minimizers by Schur uniqueness.
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Hue
open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Combined Combined.Axial
open Schur.Estimate LatticePaths Prediction Germ Stationary
open ScoreRows ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.XJ.Match.Compatible.LocalLift
variable {l : ℕ+} {M : Shape} {β τ r c : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    {P : Potential l M} {S : EdgeRows l M} (rep : Representative B P S r c)
    {k : ℤ} {p : Setup l τ k} {H : ℝ}

def selectColor (j : Axis) (u : Row M) : Row M :=
  fun i => if i.2 = 0 then u (i.1,j) else 0

lemma slice_each (w : Space2 l M) (j : Axis) :
    (grid l M).slice (Vacuum.components (vel (fill w)) j) :=
  tree_tangent (filled_jet (g := fun t : ℝ => t • w) (zero_smul _ w) (ray_linear w))
    (Eventually.of_forall fun _ => raw_tree_point _) _

lemma copy_input (j : Axis) (u : Row M) :
    Vacuum.components (vel (assemble M (selectColor j u))) 0 =
      Vacuum.components (vel (assemble M u)) j := by
  funext x i
  rw [Vacuum.components,Vacuum.components,vel,vel,color_algebra,color_algebra]
  change Complex.ofReal (selectColor j u ((x,i),0)) = Complex.ofReal (u ((x,i),j))
  simp [selectColor]

include old ht in
theorem monochrome (j : Axis) (u : Row M) (e : Edge l M) :
    fill (Slice.response B (assemble M (selectColor j u))) e 0 =
      fill (Slice.response B (assemble M u)) e j := by
  obtain ⟨hb,hc,_⟩ := Schur.history (tower_properties (data old).2.1).1
  have m := MatrixData.Axial.actual B old 0 ht (assemble M (selectColor j u))
  have t := MatrixData.Axial.actual B old j ht (assemble M u)
  rw [copy_input,Schur.physical hb ht] at m
  rw [Schur.physical hb ht] at t
  have eq := Schur.unique hb ht hc (slice_each _ _) (slice_each _ _) m t
  have z := congrFun (congrFun eq e.1) e.2
  rw [Vacuum.components,Vacuum.components,vel,vel,color_algebra,color_algebra] at z
  exact Complex.ofReal_injective z

#print axioms slice_each
#print axioms copy_input
#print axioms monochrome
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
