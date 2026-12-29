import ActualMove

/-!
# One nested analytic history with control of all signed errors
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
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



/-- The steps in the retained schedule have a fixed blocking factor back to Wilson. -/
def WilsonPast (l : ℕ+) (τ : ℝ) {M : Shape} (β : ℝ) (Y : Field M → ℝ) :=
  ∃ m C, Inputs.Stage l τ m M β C Y

lemma scheduled_stage (plan : Schedule (Recorded p.t p.c p.b k book) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z₀ 0).grid (z₀ 0).coupling k i v I J T')
    (pre : p.dataAt γ K n z₀) (hi : i ≤ n)
    (ok : Solved τ v.grid v.coupling v.cov v.action) :
    Inputs.Stage l τ i v.grid v.coupling v.cov v.action := by
  induction plan with
  | start v a e tag =>
    have init := pre.init
    rw [← recorded_level tag] at init
    rw [init.2.1,init.2.2]
    exact .start _ init.1
  | @next j M β C A G F B I J T E U ε past he z sq hs move tag ih =>
    have w := recorded_level (last_record past)
    have link : LinkCosts p.s₁ p.s₂ τ p.t p.c p.R p.K γ K (z₀ j) (z₀ (j+1)).grid :=
      pre.spectrum j hi
    rw [← recorded_level tag] at link
    exact .step (ih (Nat.le_of_succ_le hi) (link w.symm move).1) B ok

inductive Ladder (p : Setup l τ k) (γ K A C ρ : ℝ) {N : Shape} (W : Laws N) :
    ℕ → {M : Shape} → ℝ → (Field M → ℝ) → Laws M → Laws M → Type where
  | bare {M : Shape} {β : ℝ} {Y : Field M → ℝ} {I J : Laws M}
      (here : GridReceipt p γ K A C ρ 0 β W I J) :
      Ladder p γ K A C ρ W 0 β Y I J
  | step {j : ℕ} {M : Shape} {β ε : ℝ} {Y P : Field (fine l M) → ℝ}
      {I J : Laws (fine l M)} {B : Branch l M β τ Y} {E : Branch l M β τ P}
      {U : Comparison.Window l M}
      (old : Ladder p γ K A C ρ W j β Y I J)
      (he : 0 < ε) (rad : ε ≤ p.ε) (sq : β*ε^2 = (l.val:ℝ))
      (hs : 0 ≤ heat τ ε)
      (form : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ K B E J U hs ∧ WilsonPast l τ β Y)
      (source : ExactSource p.s₂ E p.t p.c ε p.ε J.a ∧ p.s₂.r = p.s₁.r ∧
        Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B E U)
      (ad : Forest.Forward U.cut p.r₀ p.r₀)
      (loss : EdgeToll p ρ j β J U.cut hs)
      (here : GridReceipt p γ K A C ρ (j+1) (β/l.val) W
        (I.out (Comparison.Cut.whole l M) hs) (J.out U.cut hs)) :
      Ladder p γ K A C ρ W (j+1) (β/l.val) B.output
        (I.out (Comparison.Cut.whole l M) hs) (J.out U.cut hs)

lemma Ladder.here {W : Laws N} {I J : Laws M} {Y : Field M → ℝ}
    (path : Ladder p γ K A C ρ W i F Y I J) : GridReceipt p γ K A C ρ i F W I J := by
  cases path with
  | bare here => exact here
  | step _ _ _ _ _ _ _ _ _ here => exact here

set_option maxHeartbeats 1100000 in
theorem build_ladder (plan : Schedule (Recorded p.t p.c p.b k book) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z₀ 0).grid (z₀ 0).coupling k i v I J T')
    (prices : book.Balanced p.s₂ p.t p.L p.T n)
    (seq : ∀ j < n, RowStep l (z₀ j) (z₀ (j+1)))
    (sharp : Sharp l book p.C₂ p.C₃ n) (hi : i ≤ n)
    (price : Forest.Prices p.c₀ D)
    (pre : p.dataAt γ K n z₀)
    (hl : 2 ≤ l.val) (ht : 0 < τ) (g : 0 < ρ)
    (en : Schedule.every (Energy p.C₃ p.r p.t p.s₂.r) plan)
    (ball : Schedule.every (BallTest p.C p.c₀ p.t₀) plan)
    (ad : Schedule.admits p.r₀ p.r₀ plan)
    (good : ∀ B ≥ F, ∀ M, WindowSize a V B M →
      PreparedAt p (p.dataAt γ K) D V A ρ m B M)
    (le : F ≤ v.coupling) (sz : WindowSize a V v.coupling v.grid) :
    Nonempty (Ladder p γ K A (p.rate D) ρ (original z₀ k) i v.coupling v.action I J) := by
  induction plan with
  | start =>
    exact ⟨.bare (grid_receipt _ prices seq sharp hi price pre hl ht g en ball ad (good _ le _ sz))⟩
  | @next j M β X Y G F' B I J T E U ε past e z sq hs move tag ih =>
    have w := good _ le _ sz
    have f := zero_lt_one.trans_le (p.large.trans w.large)
    have q := grid_receipt (.next past e z sq hs move tag) prices seq sharp hi price pre hl ht g
      en ball ad w
    have hg := Nat.le_of_succ_le hi
    obtain ⟨L⟩ := ih hg en.1 ball.1 ad.1 (le.trans (beta_before l f)) (size_before l sz)
    obtain ⟨rad,h⟩ := cut_of_move pre prices hi past e sq move tag
    have loss := edge_toll hl g L.here w hs (heat_step e ht sq) ad.2 q
    have src := source_of_move pre prices hi past e sq move tag
    have link : LinkCosts p.s₁ p.s₂ τ p.t p.c p.R p.K γ K (z₀ j) (z₀ (j+1)).grid :=
      pre.spectrum j hi
    rw [← recorded_level tag] at link
    have old := (link (recorded_level (last_record past)).symm move).1
    have origin := scheduled_stage past pre hg old
    exact ⟨.step L e rad sq hs ⟨h,_,_,origin⟩ ⟨src,pre.same,move⟩ ad.2 loss q⟩

#print axioms scheduled_stage
#print axioms Ladder.here
#print axioms build_ladder

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
