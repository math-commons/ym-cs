import LiftExact
import LiftUnit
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

lemma GoodLaw.centered (x : Anchor p J (anchoredLog p J)) (y : Anchor p J' (anchoredLog p J'))
    (z : GoodLaw s p.t p.c (Forest.count N*C) J J') (u : AngleBox M p.c) :
    ‖perLog p J u - perLog p J' (pulledBox s u)‖ ≤ 2*C := by
  obtain ⟨ξ,_,E,c,w⟩ := z .signed
  have h := x.exact_log (s := s) y (ξ := ξ) c (fun j => (w j).2) u
  apply unit_log (s := s)
  rw [h]
  exact (norm_sub_le ..).trans ((add_le_add (w u).1 (w (origin p M)).1).trans_eq (by ring))

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
