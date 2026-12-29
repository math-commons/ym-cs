import DepthStepTest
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

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
variable {v w v' w' : Level} {S : Sub v w} {S' : Sub v' w'}
  {g : LawIndex → Rule v w} {g' : LawIndex → Rule v' w'}
  {z₁ z₂ : ℕ → Level} {book : Ledger z₁} {book' : Ledger z₂}
  {m n' r i : ℕ} {η ε δ B₀ : ℝ}

/-- A one-step comparison with the actual ledger indices, obtained by
matching the output grids. The two incoming grids then coincide too. -/
theorem comparedStep.lift (u : comparedStep p η B₀) (M : Shape)
    (B D ε : ℝ) (d : 0 < D) (e : 0 < ε) :
    ∃ (δ : ℝ) (d₀ : ℕ), 0 < δ ∧ ∀ {n n' : ℕ}, d₀ ≤ n → d₀ ≤ n' →
      ∀ {v w v' w' : Level} {S : Sub v w} {S' : Sub v' w'}
        {g : LawIndex → Rule v w} {g' : LawIndex → Rule v' w'},
      Taken p n S g → Taken p n' S' g' → w.grid = M → ∀ (eq : w.grid = w'.grid),
      w.coupling = w'.coupling → B₀ ≤ w.coupling → w.coupling ≤ B →
      ∀ (a : YMCS.AnalyticHistory.Family v.grid) (b : YMCS.AnalyticHistory.Family v'.grid)
        (x : YMCS.AnalyticHistory.Family v.grid),
        Live p (3*p.T/4) a → Live p (3*p.T/4) b → Live p D x →
        ∀ (eq' : v.grid = v'.grid), nearSum p δ a (pullFamily eq' b) x →
        ∃ y E, Live p E y ∧
          YMCS.AnalyticHistory.fits p.s₂.disk.data.pos (y - S.run x) (η*D) ∧
          nearSum p ε (evolve S (g .signed) a) (pullFamily eq (evolve S' (g' .signed) b)) y := by
  obtain ⟨δ,d₀,δp,f⟩ := u M B D ε d e
  refine ⟨δ,d₀,δp,?_⟩
  intro n n' dn dn' v w v' w' S S' g g' s s' m eq j lo hi
  subst M
  cases s with
  | @actual M β C A G F S g _ B T stage ok cut temp bill data =>
    have a : Physical p n M (β/l.val) S (g .signed) :=
      .intro B T stage ok cut temp bill (data .signed)
    cases s' with
    | @actual N β' C' A' G' F' S' g' _ B' T' stage' ok' cut' temp' bill' data' =>
      change M = N at eq
      subst N
      have b : Physical p n' M (β'/l.val) S' (g' .signed) :=
        .intro B' T' stage' ok' cut' temp' bill' (data' .signed)
      change β/l.val = β'/l.val at j
      rw [← j] at b
      intro x y z hx hy hz _ hw
      exact f _ _ dn dn' _ lo hi a b x y z hx hy hz hw

abbrev BoundRun (p : Setup l τ k) (η : ℝ) (H₀ m n : ℕ)
    {z : ℕ → Level} (u : Ledger z) (x : ∀ i, YMCS.AnalyticHistory.Family (z i).grid) :=
  Segment p.s₂.disk.data.pos (p.t/2) (price p) (2*p.T) η H₀ u.W m n x

lemma build_top (h : Record p H₀ n book) (h' : Record p H₀ n' book')
    (eq : (z₁ n).grid = (z₂ n').grid) (η : ℝ) (e : 0 < ε) :
    ∃ x, BoundRun p η H₀ n n book x ∧
      nearSum p ε (book.rows n .signed) (pullFamily eq (book'.rows n' .signed)) (x n) := by
  let a := book.rows n .signed
  let b := pullFamily eq (book'.rows n' .signed)
  let y : ∀ i, YMCS.AnalyticHistory.Family (z₁ i).grid := fun _ => 0
  let x := Function.update y n (a-b)
  have r : x n = a-b := Function.update_self _ _ _
  have k := h.valid.1
  have u : Live p (3*p.T/4) a := h.2.2.1 n le_rfl _
  have v : Live p (3*p.T/4) b := pull_live eq (h'.2.2.1 n' le_rfl _)
  refine ⟨x,⟨?_,fun i mi hi => (by omega : False).elim⟩,?_⟩
  · intro i mi hi
    obtain rfl := le_antisymm hi mi
    rw [r,Nat.sub_self,allowance_start]
    exact (u.sub v).weaken (by linarith)
  rw [r]
  exact near_begin e

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
