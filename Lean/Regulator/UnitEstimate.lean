import UnitSample
import NewtonPositive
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
open YMCS.Torus.ShortTrace
variable {R : ℝ} {Qhist : ℝ → ℕ → Shape → ℂ}
variable {Q₀ : Shape → ℂ} {f₀ : Shape → ℝ}

variable {δ₁ B₀ : ℝ}

variable {j₁ L : ℝ}
def tableValue (R F : ℝ) (E : ℝ → Table → Table) (Q : Shape → ℂ) (M : Shape) :=
  E F (samples R F Q) (M 0).val (M 1).val (M 2).val

def confined (R L F : ℝ) (M : Shape) := ∀ i, bandIndex R L F (M i).val

lemma confined.as_dim (M : Shape) :
    Torus.Bridge.Chart.dim (M 2).val (M 0).val (M 1).val = M := by
  funext i
  apply PNat.eq
  fin_cases i <;> exact length_val (PNat.pos _)

lemma confined.size (m : confined R L F M) (a : 0 < R) (b : 0 < F) :
    Forest.count M ≤ L^3 * F^3 := by
  have h := base_size a b (m 0) (m 1) (m 2)
  rwa [confined.as_dim,← sq,← pow_succ] at h

def Guesses (l : ℕ+) (k : ℤ) (Qhist : ℝ → ℕ → Shape → ℂ) (R L j₁ δ : ℝ) (cen : ℝ → ℕ → LawIndex → ℂ)
    (E : ℝ → Table → Table) :=
  ∀ᶠ F in atTop, ∀ n W, Reads R F (exp (-(j₁*F))) (centerAt l k cen F n) (excess l k F n) W →
    ∀ M, confined R L F M →
    Adjacent (exp (-(δ*F))) (tableValue R F E W M : ℂ)
      (Complex.exp ((excess l k F n M - Forest.count M * payment l k Qhist R cen F n:ℝ):ℂ))

lemma ReadingRange.extrapolate (h : ReadingRange l k Qhist R j₁ cen) (a : 0 < R)
    (v : 0 < j₁) (s : SurfaceBound k) (u : 0 < L) :
    ∃ δ E, 0 < δ ∧ Guesses l k Qhist R L j₁ δ cen E := by
  have c := h.shift s a v
  obtain ⟨B₀,_,b⟩ := c.control l s a u u u
  obtain ⟨E,d,g,x⟩ := (c.balanced l s).extend a (half_pos (half_pos v)) L
  refine ⟨d/2,E,half_pos g,?_⟩
  filter_upwards [x,h.initial a v s,b,cost_real g B₀] with F t z q y n W w M e
  have j := t n _ (z n W w) _ _ (e 0) (e 1) _ (e 2)
  have r := (restores_real j (q n _ _ _ (e 0) (e 1) (e 2)) y.1).weaken y.2
  unfold corrected observed at r
  rw [confined.as_dim] at r
  exact r

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
