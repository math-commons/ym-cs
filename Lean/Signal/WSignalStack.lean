import WSignalLaw
/-!
# The shell count recovers the prescribed fixed signal scale
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace
namespace Signal
open YMCS.Torus.Bridge YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
variable {θ : ℝ}
open YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
  YMCS.Torus.WilsonLoop.Time.Separation
variable {N : Shape} {f : Bump}
variable {L a p : ℕ} {α z ρ β₀ : ℝ}
  (d : 0 < θ) (v : θ < 1/2) (g : 1 ≤ θ^2*L)
  (w : 0 < α) (P : 0 < z) (e : θ = Real.exp (-ρ/(α*z)))
  (s : Real.sqrt θ ≤ α/2) (t : 4*α*z ≤ ρ) (side : α*L/2 ≤ a)

def stack (ρ α z : ℝ) := ⌊ρ/(2*α*z)⌋₊

include d v g in
lemma length_le : (Momentum.length L θ:ℝ) ≤ θ*L := by
  rw [Momentum.length,Nat.cast_add,Nat.cast_one]
  have k : θ^2*L ≤ θ/2*L := by gcongr; nlinarith
  linarith only [k,g,Nat.floor_le (show 0 ≤ θ*L/4 by positivity)]

include w P t in
lemma stack_lower : ρ/(4*α*z) ≤ stack ρ α z := by
  have h : 1 ≤ ρ/(4*α*z) := (one_le_div (by positivity)).mpr t
  have x := Nat.lt_floor_add_one (ρ/(2*α*z))
  have q : ρ/(2*α*z) = 2*(ρ/(4*α*z)) := by ring
  unfold stack
  linarith only [q,h,x]

include w P t in
lemma stack_pos : 0 < stack ρ α z := by
  have h := stack_lower w P t
  have a := (one_le_div (show 0 < 4*α*z by positivity)).mpr t
  exact_mod_cast (show (0:ℝ) < stack ρ α z by linarith only [a,h])

#print axioms length_le
#print axioms stack_lower
#print axioms stack_pos
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
