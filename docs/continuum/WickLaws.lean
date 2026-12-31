import WickCarry
import PathInputs
/-!
# Conditional and terminal integrations in the selected coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical Matrix
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
open YMCS.Curvature.Block.Matching Cluster
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.CloverTail
open YMCS.CloverTail.Wick (finished)
open YMCS.CloverTail.Gaussian (tri tree trilinear)
open YMCS.AnalyticHistory.Powers (Face)

variable {l : ℕ+} {τ : ℝ} {g L : ℝ}
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b n k : ℕ}

open YMCS.Curvature.Block
open PairStep PairStep.Inherited Transport
open ProbabilityTheory
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path) (ht : 0 < τ) (q : t.Readings)


variable (j : Fin (A.h.n+1))

def coord (a : (t.edge j).first.Tangent) :=
  fun f => t.microscopic j f a

def outcoord (a : (t.edge j).last.Tangent) :=
  A.coord t j (Route.lowMap (t.edge j).w.D a)

def piece (i : ℕ) := (t.frame 0).scale⁻¹ • A.curls t ht q i
def past (i : ℕ) := YMCS.CloverTail.Wick.prior (A.piece t ht q) i

theorem past_succ (i : ℕ) :
    A.past t ht q (i+1) = A.past t ht q i + A.piece t ht q i :=
  sum_range_succ _ _

include ht q in
theorem base_pos : 0 < (t.frame 0).scale :=
  ((t.schur ht (t.pairCores q)).step 0).positive

theorem coord_zero : A.coord t j 0 = 0 := by
  ext f
  exact map_zero (t.microscopic j f)

theorem coord_back (i : Fin (A.h.n+1)) (d : i ≤ j) (a : (t.edge j).first.Tangent) :
    A.coord t i (t.back i j d a) = A.coord t j a := funext (t.common_input i j d a)

section
local instance modeMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance modeBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

theorem high_step :
    Moments.Step (t.kernel ht q j) (A.coord t j) (A.outcoord t j) (A.piece t ht q j.val) := by
  refine ⟨by erw [outcoord,map_zero]; exact A.coord_zero t j,fun a => ?_⟩
  let T := t.pairCores q j
  refine Moments.of_coordinates _ (t.inputMode j T) _
    (fun z => Route.lowMap (t.edge j).w.D a + Route.highMap ((t.edge j).form T) z)
    (fun _ => rfl) (fun z f => map_add (t.microscopic j f) _ _) ?_
  intro x y
  rw [piece,Matrix.smul_apply,smul_eq_mul,curls,dif_pos j.isLt,Matrix.of_apply,
    t.covariance_high,inv_mul_cancel_left₀ (A.base_pos t ht q).ne']

end

def lastCoord (a : (t.frame (A.h.n+1)).Tangent) :=
  A.outcoord t (Fin.last _) (Frame.pullLinear (t.after (Fin.last _)) a)

section
local instance lastMeasure : MeasurableSpace (t.EndNoise ht (t.pairCores q)) := borel _
local instance lastBorel : BorelSpace (t.EndNoise ht (t.pairCores q)) := ⟨rfl⟩

theorem terminal_step :
    Moments.Evaluation (t.schur ht (t.pairCores q)).terminal.realLaw
      (A.lastCoord t) (A.piece t ht q (A.h.n+1)) 0 := by
  refine Moments.of_coordinates (Z := t.EndNoise ht (t.pairCores q)) _ (t.terminalMode ht (t.pairCores q)) _
    (YMCS.Curvature.Block.terminal _ _) (fun _ => rfl) ?_ ?_
  · intro z i
    rw [Pi.zero_apply,zero_add]
    rfl
  · intro x y
    rw [piece,Matrix.smul_apply,smul_eq_mul,curls,dif_neg (lt_irrefl _),Matrix.of_apply,
      t.covariance_terminal,inv_mul_cancel_left₀ (A.base_pos t ht q).ne']

end

#print axioms high_step
#print axioms terminal_step

end Aligned
end YMCS.Torus.ParityClover.Grid
end
