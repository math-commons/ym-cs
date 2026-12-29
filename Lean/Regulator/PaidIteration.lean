import AlignedRules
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


def Iteration (s₁ s₂ : Scale l m₁ H₁) (R K t b d₀ τ : ℝ) (cuts : ℕ → ℝ)
    (k : ℤ) (n : ℕ) (L₀ T₀ : ℝ) (z₀ : ℕ → Level) (W : ∀ i, Sub (z₀ i) (z₀ (i+1))) :=
  ∃ g : ∀ i, Rule (z₀ i) (z₀ (i+1)),
    let x := YMCS.AnalyticHistory.iterate (M := fun i => (z₀ i).grid) W g 0
    (∀ i < n, Advances s₁ s₂ R K t b d₀ τ cuts k i L₀ T₀ (W i) (g i)) ∧
    (∀ j ≤ n, RealStored s₂.disk.data.pos (t/2) T₀ (x j)) ∧
    ∀ i < n, Accounts s₂.disk.data.pos (t/2) L₀ (W i) (x i) (g i (x i)) (x (i+1))

include geo ht hl upper ds ang lo eq rate dr budget grid past links cut sched all linear hi nn kn in
theorem paid_iteration :
    Iteration s₁ s₂ R K t b d₀ τ cuts k n (additionsCost s₁ r θ L₀ k) T₀ z₀ W := by
  have a := WilsonFree.size_nn s₁.disk
  have b₀ : 0 ≤ additionsCost s₁ r θ L₀ k := by
    apply add_nonneg (Propagation.Assembly.Moving.Sequence.price_pos h lo hi l)
    unfold localCost
    positivity
  rw [← eq] at all
  have u := all _ _ (le_refl 0) b₀
  have p : 0 ≤ T₀ := by
    rw [kn]
    unfold Propagation.Assembly.Moving.Sequence.target
    have d := zero_le_one.trans (exposure_one u.propagation w₀)
    positivity
  obtain ⟨g,y⟩ := aligned_rules geo ht hl upper ds ang lo eq rate dr budget grid p
    past links cut sched
  refine ⟨g,fun i hi => (y i hi).2,?_⟩
  have e := Retained.null_family (t := t) s₂.disk.data.pos (z₀ 0).grid
  subst T₀
  exact local_windows (M := fun i => (z₀ i).grid) S₀ W g 0 (fixed_rate h eq links)
    u linear (half_pos geo.gate.pos).ne' e.1.1 e.2 e.1.2 (fun i hi => (y i hi).1)

end
end YMCS.Torus.Vacuum.Slice.Continuation
