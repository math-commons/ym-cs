import LiftBound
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

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}

theorem ComplexWindow.periodic (w : ComplexWindow p γ D σ T₀) (r : Along p (p.dataAt γ D))
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (q : 0 < σ) (f : p.B ≤ F) (n : ℕ) (G : Shape) :
    ∃ z : AngleBox G p.c → ℂ, Continuous z ∧ Approaches p γ D σ T₀ F n z := by
  choose Y b using fun i => realized_path r f n (expand G i)
  choose z h using fun u : AngleBox G p.c =>
    cauchySeq_tendsto_of_complete (w.cauchy (u := u) r q f b)
  have a : Approaches p γ D σ T₀ F n z :=
    fun T x y _ s t _ b' u => w.near r q f b (h u) x y s t b'
  have v : TendstoUniformly (fun i u => perLog p (Y i) (pulledBox (expands G i) u)) z atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε e
    obtain ⟨T,x,y,d⟩ := expanding q T₀ F ε e
    filter_upwards [large_expands G T] with i l u
    rw [dist_comm,dist_eq_norm]
    exact (a T x y _ l (b i) u).trans_lt d
  refine ⟨z,v.continuous ?_,a⟩
  exact (Eventually.of_forall (fun i =>
    (((b i).anchored budget).1.div_const _).comp (pulled_cont (expands G i)))).frequently

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
