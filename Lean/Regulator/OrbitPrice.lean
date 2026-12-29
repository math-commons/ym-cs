import OrbitPattern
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


variable {P : AngleBox M p.c → ℂ} {U : Field M}

def exampleLaw (p : Setup l τ k) (γ D F : ℝ) (n : ℕ) (M : Shape) : Laws M :=
  if h : ∃ J, ReadAt p γ D M F n J then h.choose else Laws.start M F k

/-- The thermodynamic log per site at fixed depth, for a repeated angular pattern. -/
def repeatedLog (p : Setup l τ k) (γ D F : ℝ) (n : ℕ) (M : Shape)
    (u : AngleBox M p.c) :=
  limUnder atTop (fun j => perLog p (exampleLaw p γ D F n (expand M j))
    (pulledBox (expands M j) u))

lemma Approaches.along (x : Approaches p γ D σ T₀ F n P)
    (q : 0 < σ) {Y : ∀ i, Laws (expand M i)}
    (d : ∀ i, ReadAt p γ D (expand M i) F n (Y i)) :
    TendstoUniformly (fun i u => perLog p (Y i) (pulledBox (expands M i) u)) P atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε e
  obtain ⟨T,t,b,g⟩ := expanding q T₀ F _ e
  filter_upwards [large_expands M T] with j h u
  rw [dist_comm,dist_eq_norm]
  exact (x _ t b (expands M j) h (d j) u).trans_lt g

lemma Approaches.canonical (x : Approaches p γ D σ T₀ F n P)
    (q : 0 < σ) (r : Along p (p.dataAt γ D)) (f : p.B ≤ F) :
    repeatedLog p γ D F n M = P := by
  have w (i) : ReadAt p γ D (expand M i) F n (exampleLaw p γ D F n (expand M i)) := by
    have a := realized_path r f n (expand M i)
    rw [exampleLaw,dif_pos a]
    exact a.choose_spec
  funext u
  exact (x.along q w |>.tendsto_at u).limUnder_eq

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
