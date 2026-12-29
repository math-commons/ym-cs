import OrbitInvariant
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

lemma Approaches.ext (x : Approaches p γ D σ T₀ F n P)
    {P' : AngleBox M p.c → ℂ} (y : Approaches p γ D σ T₀ F n P')
    (r : Along p (p.dataAt γ D)) (f : p.B ≤ F) (q : 0 < σ) :
    P = P' := by
  funext u
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨T,t,b,g⟩ := expanding q T₀ F _ (half_pos e)
  obtain ⟨m,h⟩ := (large_expands M T).exists
  obtain ⟨J,z⟩ := realized_path r f n (expand M m)
  have i := x T t b (expands M m) h z u
  have k := y T t b (expands M m) h z u
  rw [norm_sub_rev] at i
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add i k).trans (by linarith))

lemma Approaches.pull (x : Approaches p γ D σ T₀ F n P)
    {Z : AngleBox N p.c → ℂ} (y : Approaches p γ D σ T₀ F n Z)
    (r : Along p (p.dataAt γ D)) (f : p.B ≤ F) (q : 0 < σ)
    (s : Rect M N) (u : AngleBox M p.c) : Z (pulledBox s u) = P u := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨T,t,b,g⟩ := expanding q T₀ F _ (half_pos e)
  obtain ⟨m,h⟩ := (large_expands N T).exists
  obtain ⟨J,z⟩ := realized_path r f n (expand N m)
  have i := y T t b (expands N m) h z (pulledBox s u)
  have k := x T t b (ahead s (expands N m)) h z u
  rw [flows,norm_sub_rev] at i
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add i k).trans (by linarith))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
