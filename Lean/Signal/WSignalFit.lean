import WSignalStack
/-!
# All dyadic shells fit inside the selected physical square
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

include w P e t in
lemma shrink : θ * 2^(stack ρ α z) ≤ Real.sqrt θ := by
  have p := (show 0 ≤ 4*α*z by positivity).trans t
  have l : 0 ≤ ρ/(2*α*z) := by positivity
  have g : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [e,← Real.exp_half]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) g _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  unfold stack
  rw [neg_div]
  linarith only [Nat.floor_le l,show ρ/(2*α*z) = (ρ/(α*z))/2 by ring]

include d v g w P e s t side in
lemma length_fit :
    width (Momentum.length L θ) (stack ρ α z) ≤ a := by
  rw [width, ← Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ θ*L*2^(stack ρ α z) := by gcongr; exact length_le d v g
    _ = θ*2^(stack ρ α z)*L := by ring
    _ ≤ α/2*L := by gcongr; exact (shrink w P e t).trans s
    _ = α*L/2 := by ring
    _ ≤ _ := side

#print axioms shrink
#print axioms length_fit
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
