import LiftCauchy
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

variable {u : AngleBox G p.c} {Y : ∀ i : ℕ, Laws (expand G i)} {z₀ : ℂ}

lemma ComplexWindow.near (w : ComplexWindow p γ D σ T₀) (r : Along p (p.dataAt γ D))
    (q : 0 < σ) (f : p.B ≤ F) (b : ∀ i, ReadAt p γ D (expand G i) F n (Y i))
    (v : Tendsto (fun i => perLog p (Y i) (pulledBox (expands G i) u)) atTop (𝓝 z₀))
    (a₁ : T₀ ≤ T) (b₁ : F ≤ exp (σ*T/2)) (s : Rect G M)
    (y : SideFloor 1 T M) (p₁ : ReadAt p γ D M F n J) :
    ‖perLog p J (pulledBox s u) - z₀‖ ≤ 2*exp (-(σ*T)) := by
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨S,h,j,k⟩ := expanding q T₀ F _ e
  refine le_of_tendsto (v.const_sub (perLog p J (pulledBox s u))).norm ?_
  filter_upwards [large_expands G S] with i g
  exact (w.join r f a₁ h b₁ j y g p₁ (b i) (periodic_match s (expands G i) u)).trans
    (by linarith)

def Approaches (p : Setup l τ k) (γ D σ T₀ F : ℝ) (n : ℕ)
    (z : AngleBox G p.c → ℂ) :=
  ∀ T : ℝ, T₀ ≤ T → F ≤ exp (σ*T/2) →
    ∀ {M} (s : Rect G M), SideFloor 1 T M → ∀ {J}, ReadAt p γ D M F n J →
      ∀ u, ‖perLog p J (pulledBox s u) - z u‖ ≤ 2*exp (-(σ*T))

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
