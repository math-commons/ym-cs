import LiftWindow
import CoreGauge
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

def Presents (p : Setup l τ k) (U : Field M) (u : AngleBox M p.c) :=
  ∃ g : Frames M, expPoint p.t u.val = rotate g U

def SectionOn (p : Setup l τ k) (M : Shape) :=
  ∀ U : Field M, Forest.flat p.r₀ U → Reenters p.t p.c U

lemma SectionOn.has (v : SectionOn p M) (h : Forest.flat p.r₀ U) :
    ∃ u, Presents p U u := by
  obtain ⟨z,i,g,e⟩ := in_chart (v _ h)
  exact ⟨⟨z,i⟩,g,e⟩

def halfValue (p : Setup l τ k) (s : Rect M N) (J' : Laws N) (u : AngleBox M p.c) :=
  Complex.exp (anchoredLog p J' (pulledBox s u)/2)

lemma Anchor.square (v : Anchor p J' (anchoredLog p J'))
    (w : ReadAt p γ D N F n J') (s : Rect M N)
    {u : AngleBox M p.c} (h : Presents p U u) :
    halfValue p s J' u ^ 2 = J'.a (s.copy U) / J'.a 1 := by
  obtain ⟨g,d⟩ := h
  obtain ⟨_,path⟩ := w
  have e : expPoint p.t (pulledBox s u).val =
      rotate (g ∘ s.project) (s.copy U) := by
    change expPoint p.t (pulled s u.val) = _
    rw [pull_exp,d]
    funext i
    simp only [Rect.copy,rotate,s.step,Function.comp_apply]
  rw [halfValue,sq,← Complex.exp_add,add_halves,eq_div_iff v.2.2.1,mul_comm,
    ← v.2.2.2 _,e,path.laws.1.a.inv]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
