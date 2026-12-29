import SignalStops
import SeparatedArrival
/-!
# Preparing arbitrary-depth histories for the separated signed arrival theorem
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

variable {S : LadderScheme l τ k} {δ R : ℝ}

structure ReadyAt (S : LadderScheme l τ k) (M : Shape) (F δ A R : ℝ) : Prop where
  fit : PacketRoom S.setup A S.slope R δ 0 0 M F
  rate : δ ≤ reduced l S.rate₀/8
  area : ∃ m, Inner S.setup m ∧ Tall m M
  path : ∀ n : ℕ, ∃ (N : Shape) (W : Laws N) (Y : Field M → ℝ) (I J : Laws M),
    ∃ path : Ladder S.setup S.rate S.bound A S.slope S.rate₀ W n (M:=M) F Y I J, Genuine path

theorem Stops.ready (t : Stops S z δ) (hz : 0 < z) (h : δ ≤ reduced l S.rate₀/8) :
    ∃ A R : ℝ, ∀ᶠ F : ℝ in atTop, ∀ M : Shape,
      (∀ i, ((M i).val:ℝ) = z*F) → ReadyAt S M F δ A R := by
  obtain ⟨m,ok⟩ := S.sectionOn
  obtain ⟨A,R,_,w⟩ := t
  refine ⟨A,R,?_⟩
  filter_upwards [w,eventually_ge_atTop (0:ℝ),eventually_ge_atTop ((m:ℝ)/z)] with F v b a M s
  obtain ⟨r,f⟩ := v M (exact_size s)
  refine ⟨⟨by simpa using b,r.intercept,r.slope⟩,h,⟨m,ok,?_⟩,f⟩
  intro i
  have t : (m:ℝ) ≤ (M i).val := by
    rw [s,mul_comm]
    exact (div_le_iff₀ hz).mp a
  exact_mod_cast t

theorem ReadyAt.land (a : ReadyAt S M F δ A R) (hl : 2 ≤ l.val)
    {W : Laws N} {I J : Laws M} {Y : Field M → ℝ}
    {path : Ladder S.setup S.rate S.bound A S.slope S.rate₀ W i F Y I J}
    {ψ : Fin n → Field M → ℂ} {t : StartMark n} {v : Fin n → ℂ} {ε : ℝ}
    (route : Travel δ path t ψ) (size : ∀ j U, ‖ψ j U‖ ≤ K) (offset : ∀ j, ‖v j‖ ≤ K)
    (osc : ∀ j U, ‖ψ j U - v j‖ ≤ ε) : Arrival R δ F K ε t v := by
  obtain ⟨m,x,y⟩ := a.area
  exact .land route hl S.expense a.rate x a.fit y size offset osc

#print axioms Stops.ready
#print axioms ReadyAt.land

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
