import LiftWindow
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

def Matches (u : AngleBox M p.c) (v : AngleBox N p.c) :=
  pulledBox (Rect.first M N) u = pulledBox (Rect.second M N) v

theorem ComplexWindow.join (w : ComplexWindow p γ D σ T₀) (r : Along p (p.dataAt γ D))
    (f : p.B ≤ F) (x : T₀ ≤ T₁) (y : T₀ ≤ T₂)
    (b : F ≤ exp (σ*T₁/2)) (c : F ≤ exp (σ*T₂/2))
    (h : SideFloor 1 T₁ M) (a : SideFloor 1 T₂ N)
    (i : ReadAt p γ D M F n J) (j : ReadAt p γ D N F n J')
    {u : AngleBox M p.c} {v : AngleBox N p.c} (e : Matches (p := p) u v) :
    ‖perLog p J u - perLog p J' v‖ ≤ 2*exp (-(σ*T₁)) + 2*exp (-(σ*T₂)) := by
  obtain ⟨z,g⟩ := r.upper f n (Rect.common M N)
  have t : Observed p (p.dataAt γ D) (Rect.common M N) F n (z n) := ⟨z,g.end_point,rfl⟩
  obtain ⟨B,A,l,_⟩ := t.path
  have d : ReadAt p γ D (Rect.common M N) F n B := ⟨A,l⟩
  have v₁ := w _ x _ b (Rect.first M N) h _ i d u
  have v₂ := w _ y _ c (Rect.second M N) a _ j d v
  rw [Matches] at e
  rw [e] at v₁
  rw [norm_sub_rev] at v₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add v₁ v₂)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
