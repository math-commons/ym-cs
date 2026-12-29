import CapTransport
import CapGrid
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

open Forest (ph ph_mul ph_positive norm_ph ph_log ph_exp align aligned direction Sector)
open scoped ComplexOrder
variable {S₀ γ : ℝ}


variable {d₁ d₃ K₁ : ℝ}

def CoreAt (s₁ s₂ : Scale l 1 1) (R K t a b c r d τ L T C₂ C₃ : ℝ) (k : ℤ)
    (n : ℕ) (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))) (cuts : ℕ → ℝ)
    (H d₁ d₃ t₃ T₃ H₀ S₀ : ℝ) :=
  ∃ (u : Ledger z) (I J : Laws (z n).grid) (T' : Profile (z n).grid)
    (plan : Schedule (Recorded t c b k u) s₁ s₂ R K t c τ cuts
      (z 0).grid (z 0).coupling k n (z n) I J T'),
    u.W = W ∧ u.Balanced s₂ t L T n ∧
    Priced u s₂.disk.data.pos t C₂ C₃ n ∧ Sharp l u C₂ C₃ n ∧
    Schedule.every (Localized t a b d k u) plan ∧
    Schedule.every (Energy C₃ r t s₂.r) plan ∧
    (∀ i ≤ n, ∃ X Y, OnLedger (z i) u k i X Y ∧ Energy C₃ r t s₂.r i (z i) Y) ∧
    (Schedule.tails d₃ t₃ T₃ plan → (Forest.far (z n).grid S₀).rare (original z k) J d₁ →
      CapReturn l C₂ C₃ H u k n J ∧
      ∀ j < n, ∃ X Y, OnLedger (z j) u k j X Y ∧ Energy C₃ r t s₂.r j (z j) Y ∧
        Y.mass / ‖(original z k).trace‖ ≤
          Real.exp (compactPrice l C₂ C₃ H z n j + (fixedPart (Forest.Fold.responseCost C₃ r (t/2) s₂.r) H₀ t₃ +
              gradient (Forest.Fold.responseCost C₃ r (t/2) s₂.r) t₃ T₃ *
                boxSize (z n) * (z j).coupling)))

theorem core_at {s₁ s₂ : Scale l 1 1} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
    (p₃ : 0 ≤ C₃) (hl : 2 ≤ l.val) (res : Reserve t a b c r s₂ ε)
    (ha : a ≤ 1) (ad : a < d) (cap : Cap M k T₀ r t s₂.r S₀)
    (p : Periods C₃ r t s₂.r H₀ M)
    (payoff : Tunable p₀ l M (Forest.Fold.responseCost C₃ r (t/2) s₂.r)
      (rateCost l C₂ C₃) H₀ t₃ T₃ d₃ B₀)
    (rooms : RoomAt p₀ B₀ (H+1) K₁ d₁)
    (h₁ : ∀ V : Field M, energy V ≤ S₀ → |Real.log ‖determinant k V‖| ≤ H)
    (h₂ : ∀ V : Field M, Forest.Fold.responseCost C₃ r (t/2) s₂.r * energy V + H₀ ≤ K₁)
    (e : (z₀ n).grid = M) (v : (z₀ n).coupling = B₀)
    (run : EnergyRun s₁ s₂ R K t a b c r d τ L₀ T₀ C₂ C₃ k n z₀ W cuts) :
    CoreAt s₁ s₂ R K t a b c r d τ L₀ T₀ C₂ C₃ k n z₀ W cuts (H+1) d₁ d₃ t₃ T₃ H₀ S₀ := by
  subst M B₀
  obtain ⟨book,w,prices,π,sharp,seq,all⟩ := run
  obtain ⟨I,J,T,plan,loc,en,_,g,_⟩ := all n le_rfl
  refine ⟨book,I,J,T,plan,w,prices,π,sharp,loc,en,?_,?_⟩
  · intro i hi
    obtain ⟨X,Y,_,_,_,_,h,k,_⟩ := all i hi
    exact ⟨X,Y,k,h⟩
  intro tests rare
  have cal := upstream_constant seq sharp hl g
    (terminal_rare prices sharp p₃ seq res ha ad plan loc en cap p payoff rooms tests h₁ h₂ rare)
  refine ⟨cal,?_⟩
  rw [← payoff.rare] at tests
  have y := preceding_of_price plan p₃ payoff.admissible prices res.live res.strict cal.1.1 cal.2 le_rfl
    le_rfl payoff.volume p en tests
  have bv : p₀.v = boxSize (z₀ n) := payoff.volume
  rw [payoff.constant,payoff.slope,bv] at y
  exact y

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
