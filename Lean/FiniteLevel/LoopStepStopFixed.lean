import LoopStepStopSchedule
/-!
# Fixed bottom count with analytic and positive evidence on the priced schedule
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

theorem fixed_stops
    (g : FixedAlong p (Evidence p γ K) M) (t : Tall p.m M) :
    ∃ H D, 0 < H ∧ Forest.Prices p.c₀ D ∧
    ∀ᶠ F : ℝ in atTop, 0 < F ∧ ∀ n : ℕ,
      ∃ (z : ℕ → Level) (I J : Laws (z n).grid),
        (z n).grid = M ∧ (z n).coupling = F ∧
        (∀ i ≤ n, (z i).coupling = F*l.val^(n-i)) ∧
        p.dataAt γ K n z ∧ Chain p γ K H z n n (z n) I J ∧
        0 < ‖(original z k).trace‖ ∧ J.mass/4 ≤ ‖(original z k).trace‖ ∧
        ‖(original z k).trace‖ ≤ 2*J.mass := by
  obtain ⟨H,D,m,d,e⟩ := g
  refine ⟨H,D,m,d,?_⟩
  filter_upwards [e] with F v
  refine ⟨v.1,fun n => ?_⟩
  obtain ⟨z,W,x,w,b,⟨pre,test⟩,book,I,J,T,plan,_,bal,_,_,loc,en,_,ret,_⟩ := v.2 n
  obtain ⟨a,j⟩ := test (by rwa [x]) book I J T plan bal loc
  exact ⟨z,I,J,x,w,b,pre,construct plan bal le_rfl pre en (j _ le_rfl) a ret.2,
    ret.1.1,ret.1.2.1,ret.1.2.2.1⟩

theorem Chain.here (q : Chain p γ K H z n i v I J) : Receipt p z n i H v I J := by
  cases q with
  | bare h => exact h
  | step _ _ _ _ _ _ _ _ h => exact h

end Stop

end Step

#print axioms Step.Stop.fixed_stops
#print axioms Step.Stop.Chain.here

end YMCS.Torus.WilsonLoop.Time
