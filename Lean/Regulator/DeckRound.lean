import DeckLinks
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

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated


variable {η γ cost : ℝ} {hs : 0 ≤ heat τ ε}
  {P' A' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'} {B' : Branch l N β τ A'}
  {W₁ : Comparison.Window l N} {J' : Laws (fine l N)}
  (a₀ : Double M N)
  (one : LayerCut t c b ε δ η γ D B E J W₀ hs)
  (two : LayerCut t c b ε δ η γ D B' E' J' W₁ hs)
  (ht : 0 < τ) (pc : 0 < c) (cb : c < b)

structure FoldBudget (l : ℕ+) (k : ℤ) (t c η γ D cost μ : ℝ) : Prop where
  gate : Gate t
  small : c ≤ 1
  bare : Squares.linkPrice * (t*c) ≤ Forest.Repeated.width
  scale : 0 ≤ η
  geo : 0 ≤ γ
  log : 0 ≤ D
  frequency : 0 < μ
  rows : μ ≤ γ
  joint : μ ≤ η/4
  initial : μ ≤ decayRate
  charge : bill k ≤ cost
  next : Comparison.multiplicity l * (288+D/2) ≤ cost

variable (budget : FoldBudget l k t c η γ D cost μ)

include budget ht pc cb in
theorem fold_round
    (first : LayerCut t c b ε δ η γ D B E J W₀ hs)
    (second : LayerCut t c b ε δ η γ D B' E' J' W₁ hs)
    (height : Tall m₀ M) (he : 0 < ε) (rad : ε ≤ δ)
    (old : FoldedAt l cost μ t c (l.val*m₀) (a₀.finer l) A A' J J') :
    FoldedAt l cost μ t c m₀ a₀ B.output B'.output (J.out W₀.cut hs) (J'.out W₁.cut hs) := by
  obtain ⟨f,g,m,n⟩ := old
  obtain ⟨dr,r₀,newTurn⟩ := next_turn a₀ second ht g
  obtain ⟨dc,c₀,newCopy⟩ := next_copy a₀ first second ht f g
  refine ⟨newCopy,newTurn,turns_step a₀ hs cb pc he (he.trans_le rad) second.window
    second.read.regular m (fun j => second.live (lawOf j)) dr r₀,?_⟩
  intro j
  have z := n j
  rw [Nat.cast_mul] at z
  exact .step z (paired_cut a₀ first.localAt second.localAt first.window second.window
    pc c₀ dc dr first.read second.read second.price m height he rad budget.joint budget.rows
    budget.scale budget.geo budget.log budget.next hs j)

include budget in
theorem fold_start (height : Tall m₀ M) (h : 4 ≤ m₀) (β : ℝ) :
    FoldedAt l cost μ t c m₀ a₀ (fun U => β * Torus.energy U) (fun V => β * Torus.energy V)
      (Laws.start M β k) (Laws.start N β k) := by
  refine ⟨?_,?_,turns_bare a₀ k β t c,?_⟩
  · exact Eventually.of_forall fun U => by simp only [(a₀.sheets U).cost]; ring
  · exact Eventually.of_forall fun V => by simp only [a₀.roll_energy]
  intro j
  apply Forest.FoldHistory.start
  intro U V y
  have e := Forest.Repeated.initial (y.circle budget.gate budget.small) height h budget.bare k β
  have nn := (bill_nn k).trans budget.charge
  have v := Forest.count_pos M
  cases j
  · change |Real.log (gauge β U)-Real.log (gauge β V)/2| ≤ _
    rw [e.1,abs_zero]
    positivity
  exact e.2.trans (mul_le_mul (mul_le_mul_of_nonneg_right budget.charge v.le)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg budget.initial) (Nat.cast_nonneg _)))
      (Real.exp_pos _).le (mul_nonneg nn v.le))

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
