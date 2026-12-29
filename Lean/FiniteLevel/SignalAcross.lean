import SignalAllowance
/-!
# Fixed stop, then short distance, then continuum approximation of the two readings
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

open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open scoped Topology

variable {X Z : ℕ → ℂ}

def CloverReadings (S : LadderScheme l τ k) (z δ K : ℝ) (X Z : ℕ → ℂ) :=
  ∀ A R : ℝ, ∀ᶠ F : ℝ in atTop, ∀ q : ℕ, (↑(nested l q).val:ℝ) = z*F →
    ReadyAt S (Torus.cube (nested l q)) F δ A R →
    ∀ ε : ℝ, 0 < ε → BudgetAt R δ F K ε →
    ∀ᶠ p : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
    ∀ {N : Shape} {W : Laws N} {Y : Field (Torus.cube (nested l q)) → ℝ}
      {I J : Laws (Torus.cube (nested l q))},
    ∀ path : Ladder S.setup S.rate S.bound A S.slope S.rate₀ W i F Y I J,
      Genuine path → Capture δ K ε q p path (X p) (Z p)

theorem CloverReadings.tests (c : CloverReadings S z δ K X Z)
    (t : Stops S z δ) (hz : 0 < z) (h : δ ≤ reduced l S.rate₀/8)
    (hl : 2 ≤ l.val) (ht : 0 < τ) (d : 0 < δ) (g : 2 ≤ K) :
    PairedTests atTop X Z := by
  obtain ⟨A,R,w⟩ := t.cube hz h (by omega)
  refine ⟨R,δ,K,d,le_trans (by norm_num) g,?_⟩
  refine (w.and_eventually ((allowances R d g).and (c A R))).mono ?_
  rintro F ⟨⟨q,eq,a⟩,b,f⟩ e u
  obtain ⟨ε,v,m,s⟩ := b e u
  filter_upwards [f q eq a ε v s] with p x
  obtain ⟨i,o⟩ := x.exists
  obtain ⟨N,W,Y,I,J,path,y⟩ := a.path i
  exact loosen_pair ((o path y).test a hl ht s) m

#print axioms CloverReadings.tests

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
