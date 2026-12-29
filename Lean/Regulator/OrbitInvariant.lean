import OrbitExact
import OrbitPerturb
import TwinGlue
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

def weightAt (P : AngleBox M p.c → ℂ) (u : AngleBox M p.c) :=
  Complex.exp ((Forest.count M:ℂ)*P u)

def Consistent (p : Setup l τ k) (P : AngleBox M p.c → ℂ) :=
  ∀ (U : Field M) (u v : AngleBox M p.c), Presents p U u → Presents p U v →
    weightAt P u = weightAt P v

theorem Approaches.orbit (w : Approaches p γ D σ T₀ F n P)
    (r : Along p (p.dataAt γ D)) (f : p.B ≤ F) (q : 0 < σ)
    (h : ∀ {N} {J : Laws N}, ReadAt p γ D N F n J → Anchor p J (anchoredLog p J)) :
    Consistent p P := by
  intro U u v i k
  choose Y b using fun j => realized_path r f n (expand M j)
  let y := fun j z => perLog p (Y j) (pulledBox (expands M j) z)
  have t (j) : Complex.exp ((Forest.count (expand M j):ℂ)*(y j u-y j v)) = 1 :=
    orbit_exp (h (b j)) (b j) (expands M j) i k
  unfold weightAt
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _),← Complex.exp_sub,← mul_sub]
  apply from_waves M q (Y := fun j => y j u-y j v) t
  filter_upwards [eventually_height q T₀ F] with j z
  have a := w _ z.1 z.2 (expands M j) (side_n M j) (b j)
  rw [show P u - P v - (y j u-y j v) = (y j v-P v)-(y j u-P u) by ring,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (a v) (a u))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
