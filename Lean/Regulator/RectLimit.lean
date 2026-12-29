import RectBulk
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


/-- Uniform convergence over depths, rectangular grids and retained
prefixes at fixed terminal coupling. -/
def BulkLimit (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop)
    (F : ℝ) (u : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ {M n x}, SideFloor 1 T M →
    Observed p Q M F n x → |x/count M-u n| < ε

theorem PressureWindow.limit (s : PressureWindow p Q σ T₀) (j : 0 < σ)
    (r : Along p Q) (f : p.B ≤ F) :
    BulkLimit p Q F (bulkLoss p Q σ T₀ F) := by
  intro ε e
  have d : Tendsto (fun T : ℝ => -(σ*T)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop j)
  have g : Tendsto (fun T : ℝ => 2*exp (-(σ*T))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp d).const_mul 2
  obtain ⟨T,a,b,c⟩ := ((eventually_ge_atTop T₀).and
    ((eventually_ge_atTop F).and (g.eventually (gt_mem_nhds e)))).exists
  refine ⟨T,?_⟩
  intro M n x h v
  exact (s.bulk r f (n := n) (T := T) (x := x/count M)
    ⟨a,b.trans (s _ a).1,M,x,h,v,rfl⟩).trans_lt c

lemma BulkLimit.unique {u v : ℕ → ℝ} (s : BulkLimit p Q F u) (t : BulkLimit p Q F v)
    (r : Along p Q) (f : p.B ≤ F) : u = v := by
  funext n
  by_contra h
  have e := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨A,a⟩ := s _ e
  obtain ⟨B,b⟩ := t _ e
  obtain ⟨m,q⟩ := exists_nat_gt (max A B)
  let M : Shape := fun _ => ⟨m+1,by omega⟩
  obtain ⟨z,g⟩ := r.upper f n M
  have y : Observed p Q M F n (z n) := ⟨z,g.end_point,rfl⟩
  have u₁ : max A B ≤ ((m+1:ℕ):ℝ) := by push_cast; linarith
  have x := a (fun i => (one_mul A).le.trans ((le_max_left _ _).trans u₁)) y
  have w := b (fun i => (one_mul B).le.trans ((le_max_right _ _).trans u₁)) y
  linarith only [x,w,abs_sub_le (u n) (z n/count M) (v n),abs_sub_comm (u n) (z n/count M)]

theorem BulkLimit.tendsto {u : ℕ → ℝ} (s : BulkLimit p Q F u) {I : Type*}
    {L : Filter I} {M : I → Shape} {x : I → ℝ}
    (a : ∀ T, ∀ᶠ i in L, SideFloor 1 T (M i))
    (b : ∀ᶠ i in L, Observed p Q (M i) F n (x i)) :
    Tendsto (fun i => x i / count (M i)) L (𝓝 (u n)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨T,t⟩ := s _ e
  filter_upwards [a T,b] with i h g
  rw [Real.dist_eq]
  exact t h g

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
