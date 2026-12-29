import HessianOrigin
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open Conversion YMCS.Ward MeasureTheory YMCS.Vertices
namespace Sequence
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {A₀ : Frame.Chart} {N : ℕ} {a : ℝ} (ha : 0 < a)
variable {v w : Level} {S W : Sub v w} {P₁ : Parameters}
  {T₁ L₁ : ℝ} {k₁ : ℤ} (μ₁ : Measure Colour.Triple) [μ₁.IsAddHaarMeasure]
  (hl : 2 ≤ l.val) (ht : 0 < τ) (p₀ : 0 < t)
  (eq : s₂.r = s₁.r)
  (coup : Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q v w S W)
variable (ds : Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ q) (hi : q < 1)
  (rate : s₂.r ≤ r)
variable {F : AnalyticHistory.Family w.grid}
    (origin : Origin s₁ s₂ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q v w W F)
    {y : ℕ → Level}
    {S₀ W₀ : ∀ i, Sub (y i) (y (i+1))}
    (links : ∀ i < N, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
      (y i) (y (i+1)) (S₀ i) (W₀ i))

lemma sum_eligible {N : Shape} {F G : AnalyticHistory.Family N}
    (a : ∃ D, Invariant D t F) (b : ∃ D, Invariant D t G) :
    ∃ D, Invariant D t (F+G) := by
  obtain ⟨D,e⟩ := a
  obtain ⟨E,g⟩ := b
  let B : Domain N := ⟨_,inter_mem D.near E.near⟩
  have p : B.carrier ⊆ D.carrier := fun _ x => x.1
  have q : B.carrier ⊆ E.carrier := fun _ x => x.2
  have r : Invariant B t F := fun u _ h => e _ _ (related_widen u p h)
  exact ⟨B,r.more (fun u _ h => g _ _ (related_widen u q h))⟩

include origin in
theorem Origin.data :
    AnalyticHistory.fits s₂.disk.data.pos F (hessianCost l r q) ∧
      ∃ D, Invariant D (t/2) F := by
  cases origin with
  | hessian _ _ _ _ _ _ _ _ _ _ _ _ _ d => exact ⟨d.1,d.2.1⟩

include ht links ds ang lo rate in
theorem sequence_hessian :
    ∃ F : ∀ i, AnalyticHistory.Family (y (i+1)).grid,
      ∀ i < N, Origin s₁ s₂ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
        _ _ (W₀ i) (F i) := by
  have a (i : ℕ) : ∃ F : AnalyticHistory.Family (y (i+1)).grid, i < N →
      Origin s₁ s₂ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q _ _ (W₀ i) F := by
    by_cases k : i < N
    · obtain ⟨F,u⟩ := Coupled.stationary h ht (links i k) ds ang lo rate
      exact ⟨F,fun _ => u⟩
    · exact ⟨0,fun z => (k z).elim⟩
  choose F p using a
  exact ⟨F,p⟩

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
