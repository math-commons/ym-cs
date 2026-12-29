import HistorySetup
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

variable {m₁' : ℕ} (p : Setup l τ k)

abbrev Setup.Sample (p : Setup l τ k) (m n : ℕ) (β : ℝ) :=
  Forest.Reference l τ p.r₀ p.r₀ k n β p.C p.c₀ p.t₀ m

def Setup.Record (β : ℝ) (m₀ n : ℕ) (a : p.Sample m₀ n β) :=
  ∃ (z : ℕ → Level) (u : Ledger z) (I J : Laws (z n).grid) (T' : Profile (z n).grid)
    (plan : Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ (fun _ => p.ε)
      (z 0).grid (z 0).coupling k n (z n) I J T'),
    (z n).coupling = β ∧ (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
    u.Balanced p.s₂ p.t p.L p.T n ∧
    Priced u p.s₂.disk.data.pos p.t p.C₂ p.C₃ n ∧ Sharp l u p.C₂ p.C₃ n ∧
    Schedule.every (Localized p.t p.a p.b p.d k u) plan ∧
    Schedule.every (Energy p.C₃ p.r p.t p.s₂.r) plan ∧
    OnLedger (z n) u k n I J ∧
    (⟨a.initial,a.W⟩ : Σ M, Laws M) = ⟨(z 0).grid,original z k⟩ ∧
    (⟨a.last,a.X,a.Y⟩ : Σ M, Laws M × Laws M) = ⟨(z n).grid,I,J⟩

lemma schedule_pair
    (plan : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')
    (w : Schedule.every (BallTest p.C p.c₀ p.t₀) plan)
    (b : p.B ≤ v.coupling) (y : Forest.Wide v.grid) :
    Forest.BallPair J₁ v.coupling p.C p.c₀ p.t₀ := by
  cases i with
  | zero => cases plan; exact p.root b y
  | succ n => exact plan.ball_pair w (by omega)

theorem Setup.sample (ht : 0 < τ) (b : p.B ≤ β)
    (n : ℕ) (m : ℕ) (g : p.m ≤ m) (M : Shape) (w : Forest.Tall m M) :
    ∃ a : p.Sample m n β, a.last = M ∧ p.Record β m n a := by
  obtain ⟨z,W,e,v,js,run,get⟩ := p.run n M β b
  obtain ⟨u,_,bal,cost,sharp,_,seen⟩ := run
  obtain ⟨I,J,T,plan,loc,en,_,reg,_⟩ := seen n le_rfl
  have tall : Forest.Tall m (z n).grid := by rwa [e]
  obtain ⟨entry,all⟩ := get (fun i => g.trans (tall i)) u I J T plan bal loc
  have pair := schedule_pair p plan (all _ le_rfl) (v.ge.trans' b)
    (fun i => p.wide.trans (g.trans (tall i)))
  have chain := plan.chain ht entry
  rw [v] at pair chain
  exact ⟨⟨_,_,_,_,_,chain,tall,pair⟩,e,z,u,I,J,T,plan,v,js,bal,cost,sharp,loc,en,reg,rfl,rfl⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
