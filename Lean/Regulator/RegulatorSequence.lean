import RegulatorUpdate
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
variable {y : ℕ → Level}
  {S₀ W₀ : ∀ i, Sub (y i) (y (i+1))}
  (live : UniformFeed s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q)
  (past : Prefix l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t N y)
  (links : ∀ i < N, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
    (y i) (y (i+1)) (S₀ i) (W₀ i))

include live past in
theorem maps :
    ∃ S W : ∀ i, Sub (y i) (y (i+1)),
      ∀ i < N, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
        (y i) (y (i+1)) (S i) (W i) := by
  have r (i : ℕ) : ∃ S W, i < N → Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
      (y i) (y (i+1)) S W := by
    by_cases p : i < N
    · obtain ⟨S,W,f⟩ := couple h live (past.2.1 i p.le) (past.2.2 i p)
      exact ⟨S,W,fun _ => f⟩
    · let Z : Sub (y i) (y (i+1)) := ⟨0,0,by simp⟩
      exact ⟨Z,Z,fun h => (p h).elim⟩
  choose S W f using r
  exact ⟨S,W,f⟩

include links eq in
theorem fixed_rate (i : ℕ) (hi : i < N) :
    CloseMaps s₂.disk.data.pos (cellCost s₂.r l) (Conversion.expense ρ R J₀ δ)
      (S₀ i) (W₀ i) := by
  have k := Coupled.close h (links i hi)
  exact (show ∀ r, ∀ hr : 0 < r, r = s₁.r →
    CloseMaps hr (cellCost r l) (Conversion.expense ρ R J₀ δ) (S₀ i) (W₀ i) from by
      rintro _ _ rfl
      exact k) _ _ eq

variable (params : ℕ → Parameters) (det : ∀ i, AnalyticHistory.Family (y (i+1)).grid)
  (ready : ∀ i < N, TwoFields.Coarse.Ready s₂ (fixedCost s₁ k₁ R K + T₁) (params i))
  (cost : ∀ i < N, AnalyticHistory.fits s₂.disk.data.pos (det i) L₁)
  (cov : ∀ i < N, ∃ D, Invariant D (t/2) (det i))

include hl ht p₀ links ready cost cov in
theorem updates (n : 0 ≤ T₁) :
    ∃ g : ∀ i, Rule (y i) (y (i+1)),
      ∀ i < N, Supplies s₂.disk.data.pos (t/2) T₁ L₁ (W₀ i) (g i) ∧
        Uses s₁ s₂ τ R K t k₁ T₁ μ₁ (params i) _ _ (W₀ i) (det i) (g i) := by
  have r (i : ℕ) : ∃ g : Rule (y i) (y (i+1)), ∀ _ : i < N,
      Supplies s₂.disk.data.pos (t/2) T₁ L₁ (W₀ i) g ∧
      Uses s₁ s₂ τ R K t k₁ T₁ μ₁ (params i) _ _ (W₀ i) (det i) g := by
    by_cases p : i < N
    · obtain ⟨g,w⟩ := Coupled.update h μ₁ hl ht p₀ (links i p) n (ready i p) _ (cost i p) (cov i p)
      exact ⟨g,fun _ => w⟩
    · exact ⟨fun _ => ⟨0,0,0⟩,fun h => (p h).elim⟩
  choose g b using r
  exact ⟨g,b⟩

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
