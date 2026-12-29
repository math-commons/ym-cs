import TowerExact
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

lemma top_close (w : ComplexWindow p γ D σ T₀)
    (t : T₀ ≤ T) (y : F ≤ exp (σ*T/2))
    (m : SideFloor 1 T M) (v : ReadAt p γ D M F n J)
    (q : Anchor p J (anchoredLog p J))
    (d : Forest.count M*(2*exp (-(σ*T))) ≤ 1)
    (s : Rect M N) (v' : ReadAt p γ D N F n J') :
    Nearest p J (weightAt (topLog p s J')) (2*(Forest.count M*(2*exp (-(σ*T))))) := by
  rintro U h u ⟨g,e⟩
  have b : reducedAt p J U = Complex.exp (anchoredLog p J u) := by
    rw [v.inside h e,q.2.2.2 u,mul_div_cancel_left₀ _ q.2.2.1]
  rw [b]
  apply close_exp _ d
  rw [← per_total,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Forest.count_pos _),norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (w _ t _ y s m n v v' u) (Forest.count_pos _).le

def topCap (p : Setup l τ k) (s : Rect M N) (J' : Laws N) :=
  glue p (weightAt (topLog p s J'))

lemma top_measurable (v : Consistent p (topLog p s J'))
    (m : SectionOn p M) (a : Anchor p J' (anchoredLog p J')) :
    Measurable (topCap p s J') := by
  have u : Agrees p (weightAt (topLog p s J')) :=
    fun {_} _ {_ _} i k => v _ _ _ i k
  exact u.measurable m (((a.1.div_const (Forest.count N:ℂ)).comp (pulled_cont s)).const_mul
    (Forest.count M:ℂ)).cexp

lemma top_composes (b : Rect G M) (d : Rect M N) (u : AngleBox G p.c) :
    topLog p d J' (pulledBox b u) = topLog p (ahead b d) J' u := by
  rw [topLog,topLog,flows]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
