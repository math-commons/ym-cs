import SignalScale
import SchurTrial
/-!
# Pricing the unknown scalar from the same path and a zero-mean bare probe
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover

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

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}




open Filter YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.Separated
open YMCS.Marked.FiniteLevel.MixedUV.Shell YMCS.MarkedIntegral
variable {S : LadderScheme l τ k} {δ R ε : ℝ} {W : Laws N} {I J : Laws M}
  {Y : Field M → ℝ} {path : Ladder S.setup S.rate S.bound A S.slope S.rate₀ W i F Y I J}

def displaced (W : Laws N) (f : Field N → ℂ) (u : ℂ) : StartMark 1 :=
  ⟨N,W,fun _ x => f x - u⟩

theorem displaced_read {f : Field N → ℂ} (hf : Bounded f) (p : W.trace ≠ 0)
    (g : W.normalizedProbe f = 0) (u : ℂ) : (displaced W f u).read {0} = -u := by
  simp only [StartMark.read,displaced,YMCS.Marked.XJ.Match.Compatible.raw,prod_singleton]
  rw [read_sub W hf (bounded_scalar _ _),read_const p,g,zero_sub]

theorem ReadyAt.shift (a : ReadyAt S M F δ A R) (hl : 2 ≤ l.val)
    {ψ : Fin 1 → Field M → ℂ} {u : ℂ} {f : Field N → ℂ}
    (route : Travel δ path (displaced W f u) ψ) (hf : Bounded f)
    (p : W.trace ≠ 0) (g : W.normalizedProbe f = 0)
    (small : ∀ j U, ‖ψ j U‖ ≤ ε) (e : ε ≤ K) (b : 0 ≤ K) : Shift R δ F K ε u := by
  refine ⟨_,a.land hl route (fun j U => (small j U).trans e) (fun _ => ?_) ?_,
    displaced_read hf p g _⟩
  · simpa using b
  intro j U
  simpa using small j U

theorem shift_unit {u : ℂ} (s : Shift R δ F K ε u) (g : 0 < δ)
    (b : decay δ F ≤ 1/2) (k : 1 ≤ K) (e : 0 ≤ ε)
    (one : Separated.price 1 R δ F ≤ 1/2) (loss : ε * Separated.variation R δ F ≤ 1/2) : ‖u‖ ≤ 1 :=
  (s.le g b k e).trans (by linarith only [one,loss])

#print axioms displaced_read
#print axioms ReadyAt.shift
#print axioms shift_unit

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
