import TowerPaid
import TowerHeight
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

def UpperReturn (p : Setup l τ k) (γ D b V σ T₀ : ℝ) :=
  ∀ a, 0 < a → ∀ᶠ F in atTop, ∀ M, WindowSize a (V*fraction a) F M →
    SectionOn p M → ∀ n {N} {Y : Laws N}, TallTop σ T₀ F N →
      ReadAt p γ D N F n Y → ∀ s : Rect M N,
      Consistent p (topLog p s Y) ∧ Estimates p γ D F n M (b*fraction a*F) (topCap p s Y)

theorem Witnesses.finite_cover (c₀ : ComplexWindow p γ D σ T₀) (w : Witnesses p γ D V d C)
    (an : ∀ {M F n J}, ReadAt p γ D M F n J → Anchor p J (anchoredLog p J))
    (c : ∀ F, p.B ≤ F → ∀ n, CoherentAt p γ D σ T₀ F n)
    (q : 0 < b) (q₁ : 16*b ≤ σ) (q₂ : 64*b ≤ d)
    (v : 0 < B) (v₁ : B ≤ V) (v₂ : 2* |C| *B ≤ b) :
    UpperReturn p γ D b B σ T₀ := by
  intro a ha
  obtain ⟨A,i,j⟩ := w _ ha
  have h := fraction_pos ha
  have u : 0 < σ := by linarith
  filter_upwards [j,budget_for a ha q v₂ v i p.base,eventually_ge_atTop p.B,higher T₀ ha,
    enough_side u ha,higher 5 (mul_pos q h),smaller_exp (mul_pos u ha) (B*fraction a)]
    with F x y l₀ t e g d₁
  rintro M m s n N Y ⟨T,h₁,h₂,h₃,h₄⟩ h₅ s₀
  have f := zero_lt_one.trans_le (p.large.trans l₀)
  have z : WindowSize a V F M := ⟨m.1,m.2.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right v.le (min_le_left _ _)).trans v₁) (by positivity))⟩
  obtain ⟨J,o⟩ := x M z n
  have i₀ := ((c _ l₀ n).1 M).2.2
  have r := i₀.1.finite i₀.2 (an h₅) h₅ h₁ h₂ h₃ h₄ s₀
  refine ⟨r,?_⟩
  exact o.upstairs (an o.1) c₀ s₀ h₅ (an h₅) r s t e m.1 f g (rate_local ha q₁ q m f d₁)
    (rate_saved ha q₂ q f) (y _ m)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
