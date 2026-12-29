import CanonicalPrefixes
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

/-- The three classical hypotheses choose one disk for every depth.
The fixed-length linear tests and the static comparison of the boundary
link lift with the coarse Wilson field are the inputs in CanonicalPrefixes. -/
def CanonicalDisk (l : ℕ+) (τ : ℝ) :=
  ∃ (A₀ : Frame.Chart), ∃ α D J δ m Λ D₁ E q, 0 < α ∧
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
        CanonicalPrefixes s₁ s₂ A₀ τ h D K R D₀ δ J ρ t m Λ D₁ E q c (d H) H

theorem from_grid (hl : 2 ≤ l.val) (ht : 0 < τ)
    (f : CommonFeed l τ) : CanonicalDisk l τ := by
  obtain ⟨A₀,α,D,J,δ,m,Λ,D₁,E,q,p,_,j₀,_,_,s⟩ := f
  refine ⟨A₀,α,D,J,δ,m,Λ,D₁,E,q,p,?_⟩
  intro r h y
  obtain ⟨_,_,R,D₀,σ,b₀,κ,a,_,_,v,g,_,t⟩ := s r h y
  refine ⟨R,D₀,σ,b₀,κ,v,g,a,?_⟩
  intro m₁ H₁ n j
  obtain ⟨s₁,h₁,k⟩ := t m₁ H₁ n j
  refine ⟨s₁,h₁,?_⟩
  intro c u d w
  obtain ⟨K,H,p₁,p₂,z⟩ := k c u d w
  refine ⟨K,H,p₁,p₂,?_⟩
  have small : ∀ᶠ ρ in 𝓝[>] (0:ℝ), J*ρ ≤ 1 := by
    have z : Tendsto (fun ρ : ℝ => J*ρ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (a := (0:ℝ)) tendsto_id).const_mul J
    exact (z.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ a => le_of_lt a)
  filter_upwards [z,small,Retained.budget_at s₁ D R E r] with ρ fr sm sm₁ b k₁ k₂
  obtain ⟨_,all,ch,f⟩ := fr
  obtain ⟨p,rw,disk,run,s₂,eq,z₁,z₂,live,ready⟩ := f b k₁ k₂
  have le : s₂.r ≤ r := eq.le.trans (h₁.trans (mul_le_of_le_one_right h.le
    ((one_div_le_one_div_of_le one_pos (by exact_mod_cast l.property)).trans (by norm_num))))
  have an := (mul_le_mul_of_nonneg_left rw j₀).trans sm
  exact ⟨p,rw,disk,s₂,eq,z₁,z₂,canonical h ht eq disk an h₁ (sm₁ _ p rw)
    (localize h ht disk an ch.lo ch.hi le
    (every_prefix h hl ht p eq live all run ready))⟩

theorem canonical_disk (hl : 2 ≤ l.val) (ht : 0 < τ)
    {μ : ℝ} (p : 0 < μ) (k : Strict l c) (s : Smooth l τ μ c)
    (cubic : Uniform l τ 3) (quartic : Uniform l τ 4) : CanonicalDisk l τ :=
  from_grid hl ht (common_feed hl ht p k s cubic quartic)

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
