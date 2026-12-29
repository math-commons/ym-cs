import ScalarInterval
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
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

lemma fitting (v : 0 < V) : ∃ a : ℝ, 0 < a ∧ (2*a)^3 < V := by
  have h : Tendsto (fun a : ℝ => (2*a)^3) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (e.const_mul (2:ℝ)).pow 3
  have e : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  exact (e.and (h.eventually (gt_mem_nhds v))).exists

lemma calibration_box (v : 0 < a) (q : (2*a)^3 < V) :
    ∀ᶠ F in atTop, ∃ M : Shape, WindowSize a V F M ∧ log F ≤ Forest.count M := by
  filter_upwards [higher 1 v,higher 1 (show 0 < a^3 by positivity),
    eventually_ge_atTop (1:ℝ)] with F j h f
  let m : ℕ+ := ⟨⌊a*F⌋₊ + 1,by omega⟩
  have p := zero_lt_one.trans_le f
  have d : a*F ≤ m.val := by
    simpa [m] using (Nat.lt_floor_add_one (a*F)).le
  have e : (m.val:ℝ) ≤ 2*a*F := by
    change ((⌊a*F⌋₊+1:ℕ):ℝ) ≤ _
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (mul_pos v p).le,j]
  have b : Forest.count (cube m) = (m.val:ℝ)^3 := by
    rw [Bridge.Chart.count_three]
    change (m.val:ℝ)*m.val*m.val = _
    ring
  refine ⟨cube m,⟨fun _ => d,?_⟩,?_⟩
  · rw [b]
    exact (pow_le_pow_left₀ (by positivity) e 3).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right q.le (by positivity))
  rw [b]
  refine (log_le_sub_one_of_pos p).trans (le_trans ?_ (pow_le_pow_left₀ (mul_pos v p).le d 3))
  rw [mul_pow]
  have r := h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ f (by decide : (2:ℕ) ≠ 0))
    (pow_nonneg v.le 3))
  linarith only [mul_le_mul_of_nonneg_right r p.le]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
