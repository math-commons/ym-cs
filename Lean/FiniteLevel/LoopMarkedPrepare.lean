import LoopMarkedQuotaGuard
/-!
# Rate conditions for the three transfer rows and a common angular chart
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
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable

open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum.Slice.ScoreRows
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M N : Shape} {τ β t ξ Z μ₁ H₁ : ℝ} {k : ℤ}

variable {H₂ ξ₀ B₀ : ℝ} {m H : ℝ} {s : Scale l m H} {p : Setup l τ k}

lemma shrink_rates (l : ℕ+) {x y z r₀ : ℝ}
    (a : 0 < x) (b : 0 < y) (c : 0 < z) (d : 0 < r₀) :
    NearZero (fun r _ => r ≤ x ∧ r ≤ y ∧ r ≤ z ∧
      r ≤ 1/12 ∧ r/2*l.val ≤ r₀) := by
  refine ⟨min x (min y (min z (min (1/12) (2*r₀/l.val)))),by positivity,?_⟩
  intro r _ h
  obtain ⟨u,v,f,w,e⟩ := by simpa only [le_min_iff] using h
  refine ⟨1,one_pos,fun _ _ _ => ⟨u,v,f,w,?_⟩⟩
  have m := (le_div_iff₀ (by positivity)).mp e
  linarith only [m]

theorem prepare_funds (ht : 0 < τ) (z : 0 ≤ Z) :
    ∃ H₂ L : ℝ, 0 ≤ H₂ ∧
      ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ μ₁ r₀ : ℝ, 0 < μ₁ → 0 < r₀ →
      ∃ Q, NearZero Q ∧ ∀ {k : ℤ} (p : Setup l τ k), Q p.s₂.r p.t →
        Funds p Z μ₁ H₂ ∧ p.s₂.r ≤ 1/12 ∧ rateOut p.s₂ ≤ r₀ := by
  obtain ⟨L₀,centres⟩ := Centre.uniform_centres ht
  obtain ⟨μ,H₂,f,g,faces⟩ := uniform_faces ht
  obtain ⟨γ,D,w,v,diff⟩ := first_difference ht
  refine ⟨H₂,max L₀ (max ((2*First.reserve (chartFee Z)^5)^2)
    ((3*Real.exp 3*D)^2)),g,?_⟩
  intro l odd high large μ₁ r₀ e m
  obtain ⟨i,j⟩ := max_lt_iff.mp large
  obtain ⟨j₁,j₂⟩ := max_lt_iff.mp j
  have clear := clear_small ht z e (centres l odd (by omega) i)
  refine ⟨_,NearZero.both clear (NearZero.both (shrink_rates l e f w m)
    (NearZero.both chart_choice (narrow_choice l))),?_⟩
  rintro k p ⟨h,⟨a,b,c,d,y⟩,t,u⟩
  have k₁ : p.s₂.r ≤ 1 := d.trans (by norm_num)
  have k₂ : moveFactor p ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
  refine ⟨⟨h,odd,high,t,u,a,k₁,z,j₁.le,g,⟨_,b,faces⟩,
    ⟨γ,D,c,?_,diff l odd (by omega)⟩⟩,d,y⟩
  apply le_trans _ (Real.le_sqrt_of_sq_le j₂.le)
  gcongr

#print axioms shrink_rates
#print axioms prepare_funds
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
