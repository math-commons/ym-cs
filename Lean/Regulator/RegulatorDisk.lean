import CanonicalDisk
import ActualGrid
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
open Smoothing.MatrixData Criterion VacuumDensity Inputs

open Retained

/-- The stationary terms and the running corrections use the same disk through any finite
history.  The only later estimate on a history is the linear test at the chosen length. -/
def RegulatorPrefixes (C₁ : ℝ) (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart)
    (τ : ℝ) (h : 0 < r) (D K R D₀ δ J₀ ρ t m Λ D₁ E q c d : ℝ) (H₀ : ℕ) :=
  ∀ k : ℤ,
    let L₁ := localCost s₁ k + k.natAbs*C₁
    let T₁ := target l s₂.r H₀ 0 (hessianCost l r q + L₁)
    ∃ ε d₁, 0 < ε ∧ 0 < d₁ ∧
    ∀ (N : ℕ) (M : Shape) (β : ℝ), 0 < β → (Real.sqrt β)⁻¹ ≤ ε →
    ∃ (y : ℕ → Level) (S W : ∀ i, Sub (y i) (y (i+1))),
      (y N).grid = M ∧ (y N).coupling = β ∧
      Prefix l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t N y ∧
      (∀ i < N, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
        (y i) (y (i+1)) (S i) (W i)) ∧
      Cut d₁ N y (fun _ => d₁) ∧
      ∃ F, (∀ i < N, Origin s₁ s₂ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q _ _ (W i) (F i)) ∧
        ∃ Y, (∀ i < N, WilsonRatioAt l τ s₂.disk.data.pos t k L₁ (y i) (y (i+1)) (Y i)) ∧
          ((∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = H₀ →
            AnalyticHistory.Tested s₂.disk.data.pos c d (pieceMap S j r h')) →
          ∀ μ : Measure Colour.Triple, ∀ [μ.IsAddHaarMeasure], ∀ cut, Cut d₁ N y cut →
          ∃ params, Schedule s₂ (fixedCost s₁ k R K + T₁) d₁ N y cut params ∧
            Constructed s₁ s₂ τ R K t k T₁ (hessianCost l r q + L₁) N y W μ params (F+Y) 0)

def RegulatorDisk (l : ℕ+) (τ : ℝ) :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ (A₀ : Frame.Chart), ∃ α D J δ m Λ D₁ E q, 0 < α ∧
  ∀ r, ∀ h : 0 < r, r ≤ α →
    ∃ R D₀ σ b₀ κ, 0 < σ ∧ 0 < b₀ ∧ 0 < κ ∧
    ∀ m₁ H₁, 0 < m₁ → 0 < H₁ →
    ∃ s₁ : Scale l m₁ H₁, s₁.r ≤ r*(1/l.val) ∧
    ∀ c, 0 ≤ c → ∀ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) →
    ∃ (K : ℝ) (H : ℕ), 0 < K ∧ 0 < H ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ b, 0 < b → b ≤ b₀ →
        let t := (ρ*σ)*b
        0 < t ∧ t ≤ ρ ∧ Disk t J ∧
        ∃ s₂ : Scale l m₁ H₁, s₂.r = s₁.r ∧ 0 < scaleHigh s₂ ∧ scaleHigh s₂ ≤ κ*t ∧
        RegulatorPrefixes C₁ s₁ s₂ A₀ τ h D K R D₀ δ J ρ t m Λ D₁ E q c (d H) H

theorem attach_grid (f : CanonicalDisk l τ) : RegulatorDisk l τ := by
  obtain ⟨α₁,δ₁,C₁,a,b,nn,grid⟩ := Retained.Path.actual_grid l
  obtain ⟨A₀,α,D,J,δ,m,Λ,D₁,E,q,p,z⟩ := f
  refine ⟨C₁,nn,A₀,min α α₁,D,J,δ,m,Λ,D₁,E,q,lt_min p a,?_⟩
  intro r h y
  obtain ⟨R,D₀,σ,b₀,κ,v,g,c,w⟩ := z r h (y.trans (min_le_left _ _))
  refine ⟨R,D₀,σ,b₀,κ,v,g,c,?_⟩
  intro m₁ H₁ n j
  obtain ⟨s₁,h₁,o⟩ := w m₁ H₁ n j
  have le := (one_div_le_one_div_of_le one_pos
    (show (1:ℝ) ≤ l.val by exact_mod_cast l.property)).trans (by norm_num : (1:ℝ)/1 ≤ 1)
  have small := (h₁.trans (mul_le_of_le_one_right h.le le)).trans (y.trans (min_le_right _ _))
  refine ⟨s₁,h₁,?_⟩
  intro c₁ u d e
  obtain ⟨K,H,p₁,p₂,z⟩ := o c₁ u d e
  refine ⟨K,H,p₁,p₂,?_⟩
  filter_upwards [z,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds b)] with ρ f sm b q₁ q₂
  obtain ⟨pos,k,disk,s₂,eq,x,rw,all⟩ := f b q₁ q₂
  refine ⟨pos,k,disk,s₂,eq,x,rw,?_⟩
  intro k₀
  exact all k₀ _ (mul_nonneg (Nat.cast_nonneg _) nn)
    (grid s₁.disk.data.pos small pos (k.trans sm) k₀)

theorem regulator_disk (hl : 2 ≤ l.val) (ht : 0 < τ)
    {μ : ℝ} (p : 0 < μ) (k : Strict l c) (s : Smooth l τ μ c)
    (cubic : Uniform l τ 3) (quartic : Uniform l τ 4) : RegulatorDisk l τ :=
  attach_grid (canonical_disk hl ht p k s cubic quartic)

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
