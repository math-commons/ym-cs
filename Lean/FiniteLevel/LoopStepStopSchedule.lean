import LoopStepStopEvidence
import LadderPath
/-!
# One accepted schedule with exact analytic sources and signed prefix prices
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Stop
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined
open YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open YMCS.Descent
open ScoreRows.Propagation.Assembly.Moving.Sequence (Level)
open Forest.Fold (roomier)
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k} {γ K : ℝ}

open YMCS.Torus.Cells
open Comparison Comparison.Window
open ScoreRows ScoreRows.Propagation
open ScoreRows.Propagation.Assembly ScoreRows.Propagation.Assembly.Moving
open ScoreRows.Propagation.Assembly.Moving.Sequence
open Forest (Profile)
open Retained Forest.Repeated
open YMCS.AnalyticHistory Conversion

variable {M : Shape} {n i : ℕ} {z : ℕ → Level} {u : Ledger z}
  {H : ℝ} {v : Level} {I J : Laws v.grid} {T : Profile v.grid}

structure Receipt (p : Setup l τ k) (z : ℕ → Level) (n i : ℕ) (H : ℝ)
    (v : Level) (I J : Laws v.grid) : Prop where
  energy : Energy p.C₃ p.r p.t p.s₂.r i v J
  ball : BallTest p.C p.c₀ p.t₀ i v J
  scale : Real.log ((original z k).scale J / ‖(original z k).trace‖) ≤
    compactPrice l p.C₂ p.C₃ H z n i
  live : Comparison.Physical (original z k) I J

theorem receipt
    (plan : Axial.Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z 0).grid (z 0).coupling k i v I J T)
    (b : u.Balanced p.s₂ p.t p.L p.T n) (a : i ≤ n)
    (en : Axial.Schedule.every (Energy p.C₃ p.r p.t p.s₂.r) plan)
    (ball : Axial.Schedule.every (BallTest p.C p.c₀ p.t₀) plan)
    (paid : ∀ j ≤ n, Real.log (Axial.mass u k j / ‖(original z k).trace‖) ≤
      compactPrice l p.C₂ p.C₃ H z n j) :
    Receipt p z n i H v I J := by
  refine ⟨plan.last en,plan.last ball,?_,plan.run.forget.realized.1⟩
  rw [read_mass b a p.room.live.le p.room.strict plan.run]
  exact paid _ a

inductive Chain (p : Setup l τ k) (γ K H : ℝ) (z : ℕ → Level) (n : ℕ) :
    ℕ → (v : Level) → Laws v.grid → Laws v.grid → Prop where
  | bare {v : Level} {I J : Laws v.grid} (q : Receipt p z n 0 H v I J) :
      Chain p γ K H z n 0 v I J
  | step {j : ℕ} {M : Shape} {β ε : ℝ} {C : Schur.Cov (fine l M)}
      {Y P : Field (fine l M) → ℝ} {G : Dens (fine l M)} {F : Dens M}
      {I J : Laws (fine l M)} {B : Branch l M β τ Y} {E : Branch l M β τ P}
      {U : Comparison.Window l M}
      (old : Chain p γ K H z n j ⟨fine l M,β,C,Y,G⟩ I J)
      (he : 0 < ε) (rad : ε ≤ p.ε) (sq : β*ε^2 = (l.val:ℝ))
      (hs : 0 ≤ heat τ ε)
      (form : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ K B E J U hs ∧ WilsonPast l τ β Y)
      (source : ExactSource p.s₂ E p.t p.c ε p.ε J.a ∧ p.s₂.r = p.s₁.r ∧
        Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B E U)
      (ad : Forest.Forward U.cut p.r₀ p.r₀)
      (q : Receipt p z n (j+1) H ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩
        (I.out (Comparison.Cut.whole l M) hs) (J.out U.cut hs)) :
      Chain p γ K H z n (j+1) ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩
        (I.out (Comparison.Cut.whole l M) hs) (J.out U.cut hs)

theorem construct
    (plan : Axial.Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z 0).grid (z 0).coupling k i v I J T)
    (b : u.Balanced p.s₂ p.t p.L p.T n) (a : i ≤ n)
    (pre : p.dataAt γ K n z)
    (en : Axial.Schedule.every (Energy p.C₃ p.r p.t p.s₂.r) plan)
    (ball : Axial.Schedule.every (BallTest p.C p.c₀ p.t₀) plan)
    (ad : Axial.Schedule.admits p.r₀ p.r₀ plan)
    (paid : ∀ j ≤ n, Real.log (Axial.mass u k j / ‖(original z k).trace‖) ≤
      compactPrice l p.C₂ p.C₃ H z n j) :
    Chain p γ K H z n i v I J := by
  induction plan with
  | start => exact .bare (receipt _ b a en ball paid)
  | @next j M β X Y G F B I J T E U ε past e c sq hs move tag ih =>
    have y := receipt (.next past e c sq hs move tag) b a en ball paid
    have h := Nat.le_of_succ_le a
    obtain ⟨rad,s⟩ := cut_of_move pre b a past e sq move tag
    have src := source_of_move pre b a past e sq move tag
    have link : LinkCosts p.s₁ p.s₂ τ p.t p.c p.R p.K γ K (z j) (z (j+1)).grid :=
      pre.spectrum j a
    rw [← recorded_level tag] at link
    have old := (link (recorded_level (last_record past)).symm move).1
    have origin := scheduled_stage past pre h old
    exact .step (ih h en.1 ball.1 ad.1) e rad sq hs ⟨s,_,_,origin⟩ ⟨src,pre.same,move⟩ ad.2 y

end Stop

end Step

#print axioms Step.Stop.receipt
#print axioms Step.Stop.construct

end YMCS.Torus.WilsonLoop.Time
