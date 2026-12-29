import DepthLiftStep

/-! Work back a fixed number of steps to choose the tolerances, then
propagate finite, invariant representatives on the first ledger. -/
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

set_option maxHeartbeats 600000 in
theorem comparedStep.chain (u : comparedStep p η B₀) (hz : 0 ≤ B₀)
    (hp : 0 < p.T) (no : 0 ≤ η) (slack : exposure (price p) H₀ * η ≤ 1/8)
    (r : ℕ) (M : Shape) (B ε : ℝ) (he : 0 < ε) :
    ∃ d : ℕ, ∀ {n n' : ℕ}, d+r ≤ n → d+r ≤ n' →
      ∀ {z₁ z₂ : ℕ → Level} {book : Ledger z₁} {book' : Ledger z₂},
        Record p H₀ n book → Record p H₀ n' book' →
        (z₁ n).grid = M → ∀ eq : (z₁ n).grid = (z₂ n').grid,
        (z₁ n).coupling = (z₂ n').coupling →
        B₀ ≤ (z₁ n).coupling → (z₁ n).coupling ≤ B →
        ∃ x, BoundRun p η H₀ (n-r) n book x ∧
          nearSum p ε (book.rows n .signed) (pullFamily eq (book'.rows n' .signed)) (x n) := by
  induction r generalizing M B ε with
  | zero =>
    refine ⟨0,?_⟩
    intro n n' _ _ z₁ z₂ book book' h j _ eq _ _ _
    exact build_top h j eq _ he
  | succ r ih =>
    have ep : 0 ≤ price p := by unfold price cellCost; positivity
    have dn := allowance_pos ep (show 0 < 2*p.T by positivity) H₀ r
    obtain ⟨δ,d₁,v,step⟩ := u.lift M B _ ε dn he
    obtain ⟨d₂,f⟩ := ih (fine l M) (B*l.val) δ v
    refine ⟨max d₁ d₂,?_⟩
    intro n n' a b z₁ z₂ book book' s t grid eq coupling lo hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨n',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n' ≠ 0 by omega)
    have l₁ : Taken p n (book.W n) (book.g n) := s.1 n (Nat.lt_succ_self _)
    have l₂ : Taken p n' (book'.W n') (book'.g n') := t.1 n' (Nat.lt_succ_self _)
    have a₁ := l₁.prev
    have a₂ := l₂.prev
    have prev := a₁.1.trans ((congrArg (fine l) eq).trans a₂.1.symm)
    have c := a₁.2.trans ((congrArg (fun x : ℝ => x * l.val) coupling).trans a₂.2.symm)
    have low := lo.trans (le_mul_of_one_le_right (hz.trans lo)
      (show (1:ℝ) ≤ l.val by exact_mod_cast l.property))
    obtain ⟨x,pr,near⟩ := f (n := n) (n' := n') (by omega) (by omega) s.shorter t.shorter
      (a₁.1.trans (congrArg (fine l) grid)) prev c (low.trans_eq a₁.2.symm)
      (a₁.2.trans_le (mul_le_mul_of_nonneg_right hi (by positivity)))
    have alive := pr.live n (Nat.sub_le n r) le_rfl
    have er : n-(n-r) = r := by omega
    rw [er] at alive
    obtain ⟨y,E,live,res,good⟩ :=
      step (n := n) (n' := n') (by omega) (by omega) l₁ l₂ grid eq coupling lo hi _ _ _
        (s.2.2.1 n (by omega) .signed) (t.2.2.1 n' (by omega) .signed) alive prev near
    obtain ⟨P,ξ,d₃,d₄,win,close,tests⟩ := s.2.2.2
    obtain ⟨z,w,e⟩ := Segment.extend pr win (half_pos p.pos).ne' close (tests _ le_rfl)
      (by positivity) no slack (Nat.sub_le n r) live (by rw [er]; exact res)
    refine ⟨z,?_,?_⟩
    · rw [Nat.succ_sub_succ_eq_sub]
      exact w
    rw [e]
    exact good

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
