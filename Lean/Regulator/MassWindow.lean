import HistoryTrace
import ForwardEvidence
import AxialUnweighted
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

/-- The stopping lattice has dimensionless shortest length at least a
and dimensionless volume at most V. No divisibility at this scale. -/
def WindowSize (a V F : ℝ) (M : Shape) :=
  (∀ i, a*F ≤ ((M i).val:ℝ)) ∧ count M ≤ V * F^3

lemma window_room (p : Setup l τ k) (ha : 0 < a) (hv : 0 < V) :
    ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a V F M →
      Tall p.m M ∧ Periods p.C₃ p.r p.t p.s₂.r (1/8) M := by
  let P := V*(16/a)^3
  have t : Tendsto (fun F : ℝ => ⌊a*F/8⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_id.const_mul_atTop ha).atTop_div_const
      (by norm_num : (0:ℝ)<8))
  filter_upwards [t.eventually (ready_shape P p.C₃ p.T p.r p.t p.s₂.disk.data.pos),
    t.eventually (eventually_ge_atTop p.m),eventually_ge_atTop (0:ℝ)] with F g y e
  intro M s
  let j := ⌊a*F/8⌋₊
  have u : (j:ℝ) ≤ a*F/8 := Nat.floor_le (by positivity)
  have v : a*F/8 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have m : p.m ≤ j := y
  have b : (2:ℝ) ≤ j := by exact_mod_cast p.wide.trans m
  have h : Forest.Fold.roomier M j := by
    intro i
    have w : 4*(j:ℝ)+2 ≤ (M i).val := by linarith only [u,b,s.1 i]
    exact_mod_cast w
  refine ⟨fun i => by have := h i; omega,(g M h (s.2.trans ?_)).1⟩
  have d : F ≤ 16/a*j := by rw [div_mul_eq_mul_div,le_div_iff₀ ha]; nlinarith only [b,v]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e d 3) hv.le).trans_eq
    (by change V*(16/a*j)^3 = P*(j:ℝ)^3; rw [mul_pow,← mul_assoc])

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
