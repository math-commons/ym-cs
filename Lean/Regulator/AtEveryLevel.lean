import PaidIteration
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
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

variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : Grid l s₁.disk.data.pos t k L₀) (p : 0 ≤ T₀)

variable {z₀ : ℕ → Level} {S₀ W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {params : ℕ → Parameters} {c₁ d₁ d₂ : ℝ} {w₀ : ℕ}
  (past : Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z₀)
  (links : ∀ i < n, Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ
    (z₀ i) (z₀ (i+1)) (S₀ i) (W i))
  (cut : ∀ i < n, cuts i ≤ y)
  (sched : Propagation.Assembly.Moving.Sequence.Schedule s₂ (fixedCost s₁ k R K + T₀)
    d₁ n z₀ cuts params)

variable (all : EveryWindow l s₁.r R J₀ δ₀ ρ c₁ d₂ w₀)
    (linear : ∀ i ≤ n, ∀ j, ∀ a : j ≤ i, i-j = w₀ →
      YMCS.AnalyticHistory.Tested s₂.disk.data.pos c₁ d₂ (pieceMap S₀ j i a))
    (hi : θ < 1) (nn : 0 ≤ L₀)
    (kn : T₀ = Propagation.Assembly.Moving.Sequence.target l s₂.r w₀ 0
      (additionsCost s₁ r θ L₀ k))


include geo in
theorem at_every_level (f : (z₀ 0).wilson)
    (it : Iteration s₁ s₂ R K t b d₀ τ cuts k n L₀ T₀ z₀ W) :
    ∃ x : ∀ i, YMCS.AnalyticHistory.Family (z₀ i).grid,
      ∀ i ≤ n, RealStored s₂.disk.data.pos (t/2) T₀ (x i) ∧
        Recovered (fun _ _ _ => True) s₁ s₂ R K t b d₀ τ cuts (z₀ 0).grid (z₀ 0).coupling k i (z₀ i) (x i) := by
  obtain ⟨g,a,l,o⟩ := it
  let x := YMCS.AnalyticHistory.iterate (M := fun i => (z₀ i).grid) W g 0
  refine ⟨x,fun i hi => ⟨l i hi,?_⟩⟩
  induction i with
  | zero => exact initial_recovery geo f cuts (fun _ _ _ _ _ => trivial)
  | succ i ih =>
    have h₁ := Nat.le_of_succ_le hi
    exact a i hi (x i) (x (i+1)) (l i h₁).1.1 (o i hi) (ih h₁) (fun _ _ _ _ _ => trivial)

include h lo hi nn in
theorem addition_nn (s : Scale l m H) (k : ℤ) : 0 ≤ additionsCost s r θ L₀ k := by
  have a := WilsonFree.size_nn s.disk
  apply add_nonneg (Propagation.Assembly.Moving.Sequence.price_pos h lo hi l)
  unfold localCost
  positivity

end
end YMCS.Torus.Vacuum.Slice.Continuation
