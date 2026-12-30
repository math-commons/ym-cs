import WSignedPayable
import WilsonCubicPeriod
/-! The finite trial geometry on the cubic refinement schedule. -/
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

open ScoreRows.Propagation.Assembly
namespace Signal
open PairSum
open YMCS.Torus.WilsonLoop.Profile
open YMCS.Torus.WilsonLoop.Marked.Ball.Selection
variable {l : ℕ+} {m H : ℝ} (s : Scale l m H) (δ w b σ : ℝ) (d : ℕ+)
    {β x α z A B C ε : ℝ} {a n N j h : ℕ}

def gridSize (l : ℕ+) (h n : ℕ) := 10*h*l.val^n

lemma gridSize_grows (g : 2 ≤ l.val) (y : 0 < h) :
    Tendsto (gridSize l h) atTop atTop :=
  tendsto_atTop_mono (fun n => le_mul_of_one_le_left (Nat.zero_le _) (by omega : 1 ≤ 10*h))
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < l.val from g))

lemma grid_price (l : ℕ+) (h n : ℕ) (z : ℝ) :
    10*(h:ℝ)/z*l.val^n = gridSize l h n / z := by
  unfold gridSize
  push_cast
  ring

lemma grid_side (l : ℕ+) (h n : ℕ) (α : ℝ) :
    side l h (10*α) n = ⌊α * gridSize l h n⌋₊ := by
  unfold gridSize side
  push_cast
  congr 1
  ring

variable {p L : ℕ} {ρ : ℝ}
structure Layout (p a L : ℕ) (ρ α z δ : ℝ) : Prop where
  positive : 0 < δ
  thin : δ < 1/4
  above : 1 ≤ δ^2*L
  fraction : 0 < α
  period : 0 < z
  model : δ = cutoff ρ α z
  scale : Real.sqrt δ ≤ α/2
  stack : 4*α*z ≤ ρ
  floor : α*L/2 ≤ a
  size : 0 < a
  short : 8*a ≤ L
  packing : 3*a*p < L

lemma layout_floor (u : 0 < α) (b : 8*α ≤ 1) (e : 3*α*p < 1) (v : 2 ≤ α*L) :
    α*L/2 ≤ (⌊α*L⌋₊:ℝ) ∧ 0 < ⌊α*L⌋₊ ∧ 8*⌊α*L⌋₊ ≤ L ∧ 3*⌊α*L⌋₊*p < L := by
  have a := Nat.floor_le (show 0 ≤ α*L by positivity)
  have g := Nat.lt_floor_add_one (α*L)
  have t : (0:ℝ) < L := by
    by_contra! c
    linarith only [v,mul_nonpos_of_nonneg_of_nonpos u.le c]
  refine ⟨by linarith, by exact_mod_cast (show 0 < (⌊α*L⌋₊:ℝ) by linarith),?_,?_⟩
  · exact_mod_cast (show 8*(⌊α*L⌋₊:ℝ) ≤ L by
      linarith only [a,mul_le_mul_of_nonneg_right b t.le])
  · exact_mod_cast (show 3*(⌊α*L⌋₊:ℝ)*p < L by
      linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) p),
        mul_lt_mul_of_pos_right e t])

#print axioms layout_floor

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
