import TwinGlue
import TwinPrice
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

def Nearest (p : Setup l τ k) (J : Laws M) (f : AngleBox M p.c → ℂ) (ε : ℝ) :=
  ∀ U : Field M, Forest.flat p.r₀ U → ∀ u, Presents p U u →
    ‖f u - reducedAt p J U‖ ≤ ε*‖reducedAt p J U‖

lemma half_near (v : ReadAt p γ D M F n J)
    (q : Anchor p J (anchoredLog p J)) (s : Rect M N) (e : Forest.count N = 2*Forest.count M)
    (w : ∀ u : AngleBox M p.c,
      ‖perLog p J u - perLog p J' (pulledBox s u)‖ ≤ b)
    (d : Forest.count M*b ≤ 1) :
    Nearest p J (halfValue p s J') (2*(Forest.count M*b)) := by
  rintro U h u ⟨g,z⟩
  have i : reducedAt p J U = Complex.exp (anchoredLog p J u) := by
    rw [v.inside h z,q.2.2.2 u,mul_div_cancel_left₀ _ q.2.2.1]
  rw [i]
  exact close_exp (two_units (Forest.count_pos _) e (w u)) d

lemma half_agrees (u : Anchor p J' (anchoredLog p J')) (b : ReadAt p γ D N F n J')
    (v : Nearest p J (halfValue p s J') a) (q : a ≤ 1/2) :
    Agrees p (halfValue p s J') := by
  intro U h x y i j
  exact roots_agree ((u.square b s i).trans (u.square b s j).symm)
    ((v U h x i).trans (mul_le_mul_of_nonneg_right q (norm_nonneg _)))
    ((v U h y j).trans (mul_le_mul_of_nonneg_right q (norm_nonneg _)))

lemma half_measurable (u : Anchor p J' (anchoredLog p J')) (b : ReadAt p γ D N F n J')
    (v : Nearest p J (halfValue p s J') a) (q : a ≤ 1/2) (m : SectionOn p M) :
    Measurable (glue p (halfValue p s J')) :=
  Agrees.measurable (half_agrees u b v q) m ((u.1.comp (pulled_cont s)).div_const _).cexp

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
