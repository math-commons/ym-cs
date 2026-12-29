import UnitDecay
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

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

variable {cen : ℝ → ℕ → LawIndex → ℂ}
open Torus.ObservationGrid (SurfaceBound)
open Torus.Bridge.Chart (area)
def DirectEvaluation (p : Setup l τ k) (γ D V : ℝ) (cen : ℝ → ℕ → LawIndex → ℂ) :=
  ∀ a : ℝ, 0 < a → ∃ j : ℝ, 0 < j ∧ ∀ᶠ F : ℝ in atTop,
    ∀ M : Shape, WindowSize a (V*fraction a) F M → ∀ n,
      Adjacent (exp (-(j*F))) (normalizedIntegral p γ D F n M (cen F n .signed))
        (Complex.exp (excess l k F n M : ℂ))

lemma CommonScalar.integrated (h : CommonScalar p γ D σ T₀ cen) (u : 0 < σ)
    (r : CommonPeriod p γ D V) : DirectEvaluation p γ D V cen := by
  obtain ⟨b,q,e⟩ := r.2
  intro a i
  obtain ⟨_,_,g⟩ := e _ i
  have y := fraction_pos i
  have m := mul_pos q y
  obtain ⟨j,t,x⟩ := separate_charge (mul_pos u i) m (V*fraction a)
  refine ⟨j,t,?_⟩
  filter_upwards [height u i T₀,eventually_ge_atTop p.B,g,x,higher 5 m] with F w f c d o M v n
  have z := zero_lt_one.trans_le (p.large.trans f)
  obtain ⟨l₁,l₂,_⟩ := w _ le_rfl
  have s : SideFloor 1 (a*F) M := by simpa [SideFloor] using v.1
  apply ((c.2 _ v).2 n |>.measure (h F f n .signed) z l₁ (l₂.trans
    (exp_le_exp.mpr (by linarith only [mul_pos u (mul_pos i z)]))) s o).weaken
  rw [← mul_assoc σ a]
  exact d M v.2

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
