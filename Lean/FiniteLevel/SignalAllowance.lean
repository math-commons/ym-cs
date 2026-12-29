import SignalReading
/-!
# Adjusting the allowable error at each fixed stop without changing the history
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

variable {e : ℝ}

lemma loosen {t : StartMark n} {v : Fin n → ℂ} (a : Arrival R δ F K ε t v)
    (p : ε ≤ e) : Arrival R δ F K e t v := by
  cases a with
  | land t w b m f r g h y z =>
    exact .land t w b m f r g h y (fun i U => (z i U).trans p)

lemma loosen_shift {u : ℂ} (a : Shift R δ F K ε u) (p : ε ≤ e) : Shift R δ F K e u := by
  obtain ⟨t,g,h⟩ := a
  exact ⟨t,loosen g p,h⟩

lemma loosen_pair {x y : ℂ} (a : PairedTest R δ F K ε x y) (p : ε ≤ e) :
    PairedTest R δ F K e x y := by
  obtain ⟨t,v,h,r,q,u,w,z,l,m,a,L,b,n,f,d,o,β,τ,y,s,k,c,g⟩ := a
  exact ⟨t,v,loosen h p,(fun i => (r i).trans p),q.trans p,u,w,z,loosen_shift l p,
    loosen_shift m p,a,L,b,n,f,d,o,β,τ,y,s,k,c,g.trans p⟩

theorem allowances (R : ℝ) (d : 0 < δ) (g : 2 ≤ K) :
    ∀ᶠ F : ℝ in atTop, ∀ e : ℝ, 0 < e → ∃ ε : ℝ, 0 < ε ∧ ε ≤ e ∧ BudgetAt R δ F K ε := by
  filter_upwards [(decay_zero d).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (Separated.price_zero d 1 R).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with F u y e h
  have v := Separated.variation_pos R δ F
  let ε := min e (min 1 ((1/2)/Separated.variation R δ F))
  have p : 0 < ε := by unfold ε; positivity
  refine ⟨ε,p,min_le_left _ _,d,p.le,?_,g,u,y,?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  exact (le_div_iff₀ v).mp ((min_le_right _ _).trans (min_le_right _ _))

#print axioms loosen
#print axioms loosen_shift
#print axioms loosen_pair
#print axioms allowances

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
