import SignalOrigin
/-!
# The simultaneous analytic ladder retains its exact initial action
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



set_option maxHeartbeats 1100000 in
theorem genuine_ladder (plan : Schedule (Recorded p.t p.c p.b k book) p.s₁ p.s₂ p.R p.K p.t p.c τ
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
    ∃ path : Ladder p γ K A (p.rate D) ρ (original z₀ k) i v.coupling v.action I J, Genuine path := by
  induction plan with
  | start v a e tag =>
    refine ⟨.bare (grid_receipt _ prices seq sharp hi price pre hl ht g en ball ad
      (good _ le _ sz)),?_⟩
    rw [Genuine]
    have init := pre.init
    rw [← recorded_level tag] at init
    exact ⟨init.2.2,rfl,rfl⟩
  | @next j M β X Y G F' B I J T E U ε past e z sq hs move tag ih =>
    have w := good _ le _ sz
    have f := zero_lt_one.trans_le (p.large.trans w.large)
    have q := grid_receipt (.next past e z sq hs move tag) prices seq sharp hi price pre hl ht g
      en ball ad w
    have hg := Nat.le_of_succ_le hi
    obtain ⟨L,hL⟩ := ih hg en.1 ball.1 ad.1 (le.trans (beta_before l f)) (size_before l sz)
    obtain ⟨rad,h⟩ := cut_of_move pre prices hi past e sq move tag
    have loss := edge_toll hl g L.here w hs (heat_step e ht sq) ad.2 q
    have src := source_of_move pre prices hi past e sq move tag
    have link : LinkCosts p.s₁ p.s₂ τ p.t p.c p.R p.K γ K (z₀ j) (z₀ (j+1)).grid :=
      pre.spectrum j hi
    rw [← recorded_level tag] at link
    have old := (link (recorded_level (last_record past)).symm move).1
    have origin := scheduled_stage past pre hg old
    exact ⟨.step L e rad sq hs ⟨h,_,_,origin⟩ ⟨src,pre.same,move⟩ ad.2 loss q,by rw [Genuine]; exact hL⟩

#print axioms genuine_ladder

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
