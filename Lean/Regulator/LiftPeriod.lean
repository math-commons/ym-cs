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

lemma ahead (b : Rect G M) (d : Rect M N) : Rect G N :=
  fun i => dvd_trans (b i) (d i)

lemma compose_site (b : Rect G M) (d : Rect M N) (x : Site N) :
    b.project (d.project x) = (ahead b d).project x := by
  funext i
  rw [Rect.modulus,Rect.modulus,Rect.modulus,← RingHom.comp_apply,ZMod.castHom_comp]

lemma flows (b : Rect G M) (d : Rect M N)
    (u : AngleBox G p.c) :
    pulledBox d (pulledBox b u) = pulledBox (ahead b d) u := by
  apply Subtype.ext
  funext i
  change u.val ((b.project (d.project i.1.1),i.1.2),i.2) =
    u.val (((ahead b d).project i.1.1,i.1.2),i.2)
  rw [compose_site]

theorem periodic_match (b : Rect G M) (d : Rect G N) (u : AngleBox G p.c) :
    Matches (p := p) (pulledBox b u) (pulledBox d u) := by
  rw [Matches,flows b,flows d]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
