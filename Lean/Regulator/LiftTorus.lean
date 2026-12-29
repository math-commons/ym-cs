import LiftJoin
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

def expand (G : Shape) (j : ℕ) : Shape := fun i =>
  ⟨(G i).val*(j+1),by positivity⟩

lemma expands (G : Shape) (j : ℕ) : Rect G (expand G j) :=
  fun _ => dvd_mul_right _ _

lemma large_expands (G : Shape) (T : ℝ) :
    ∀ᶠ j in atTop, SideFloor 1 T (expand G j) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with j u i
  rw [one_mul]
  exact u.trans (by exact_mod_cast (show j ≤ (G i).val*(j+1) from
    (Nat.le_succ j).trans (Nat.le_mul_of_pos_left _ (G i).pos)))

lemma realized_path (r : Along p (p.dataAt γ D)) (h : p.B ≤ F) (n : ℕ) (M : Shape) :
    ∃ J, ReadAt p γ D M F n J := by
  obtain ⟨z,g⟩ := r.upper h n M
  have t : Observed p (p.dataAt γ D) M F n (z n) := ⟨z,g.end_point,rfl⟩
  obtain ⟨B,A,l,_⟩ := t.path
  exact ⟨B,A,l⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
