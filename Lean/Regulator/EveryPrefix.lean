import PhysicalPrefix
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

def EveryPrefix (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart)
    (τ : ℝ) (h : 0 < r) (D K R D₀ δ J₀ ρ t m Λ D₁ E q c d : ℝ) (H₀ : ℕ) :=
  ∀ k : ℤ, ∀ K₀ L₁, 0 ≤ K₀ → 0 ≤ L₁ →
    let T₁ := target l s₂.r H₀ K₀ L₁
    ∃ ε d₁, 0 < ε ∧ 0 < d₁ ∧
    ∀ (N : ℕ) (M : Shape) (β : ℝ), 0 < β → (Real.sqrt β)⁻¹ ≤ ε →
    ∃ (y : ℕ → Level) (S W : ∀ i, Sub (y i) (y (i+1))),
      (y N).grid = M ∧ (y N).coupling = β ∧
      Prefix l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t N y ∧
      (∀ i < N, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
        (y i) (y (i+1)) (S i) (W i)) ∧
      Cut d₁ N y (fun _ => d₁) ∧ Paid s₁ s₂ τ R K t k T₁ L₁ K₀ c d H₀ N y S W d₁

include live ht p₀ hl eq in
theorem every_prefix {d : ℝ} {H₀ : ℕ} (all : EveryWindow l s₁.r R J₀ δ ρ c d H₀)
    (run : Runs l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t)
    (tune : ∀ k : ℤ, ∀ C : ℝ, TuningAt s₂ (fixedCost s₁ k R K+C)) :
    EveryPrefix s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q c d H₀ := by
  intro k K₀ L a b T₁
  obtain ⟨u,ε,j,f,p⟩ := tune k T₁
  refine ⟨min ε u,u,lt_min f j,j,?_⟩
  intro N M β q₁ v
  obtain ⟨C,A,G,path⟩ := run N M β q₁
  obtain ⟨y,r,e⟩ := index h s₁.disk.data.pos path
  obtain ⟨S,W,z⟩ := maps h live r
  refine ⟨y,S,W,by rw [e],by rw [e],r,z,?_⟩
  exact physical_prefix h hl ht p₀ eq r z all p (by rw [e]; exact q₁)
    (by rw [e]; exact v) a b rfl

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
