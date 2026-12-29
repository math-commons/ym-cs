import SelectedPrefixes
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


variable {L₀ : ℝ}
def ClosedDisk (l : ℕ+) (τ L₀ : ℝ) :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ (A₀ : Frame.Chart), ∃ α D J δ m Λ D₁ E q, 0 < α ∧
  ∀ r, ∀ h : 0 < r, r ≤ α →
    ∃ R D₀ σ b₀ κ, 0 < σ ∧ 0 < b₀ ∧ 0 < κ ∧
    ∀ m₁ H₁, 0 < m₁ → 0 < H₁ →
    ∃ s₁ : Scale l m₁ H₁, s₁.r ≤ r*(1/l.val) ∧
    ∃ (K : ℝ) (H : ℕ), 0 < K ∧ 0 < H ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ b, 0 < b → b ≤ b₀ →
        let t := (ρ*σ)*b
        0 < t ∧ t ≤ ρ ∧ Disk t J ∧
        ∃ s₂ : Scale l m₁ H₁, s₂.r = s₁.r ∧ 0 < scaleHigh s₂ ∧ scaleHigh s₂ ≤ κ*t ∧
        ClosedPrefixes C₁ s₁ s₂ A₀ τ h D K R D₀ δ J ρ t m Λ D₁ E q L₀ H


theorem close_disk (hl : 2 ≤ l.val) (ht : 0 < τ) (room : Powers.Room l L₀)
    (f : SelectedDisk l τ L₀) : ClosedDisk l τ L₀ := by
  obtain ⟨α₁,δ₁,C₁,ag,bg,nn,grid⟩ := Retained.Path.actual_grid l
  obtain ⟨A₀⟩ := Frame.exists_chart
  obtain ⟨α,D,J,δ,p,_,j₀,_,δs,s⟩ := f
  obtain ⟨γ,m,Λ,D₁,E,q,pg,f₁⟩ := Moving.choose l ht
  refine ⟨C₁,nn,A₀,min α (min γ α₁),D,J,δ,m,Λ,D₁,E,q,lt_min p (lt_min pg ag),?_⟩
  intro r h y
  obtain ⟨b₁,b₂,b₃⟩ := (show r ≤ α ∧ r ≤ γ ∧ r ≤ α₁ from
    ⟨(le_min_iff.mp y).1,le_min_iff.mp (le_min_iff.mp y).2⟩)
  obtain ⟨_,iv,R,D₀,σ,b₀,pr,d,v,g,_,t⟩ := s r h b₁
  obtain ⟨κ,po,allow⟩ := budgets h A₀ l D D₀ R E J Λ q
  refine ⟨R,D₀,σ,b₀,κ,v,g,po,?_⟩
  intro m₁ H₁ n j
  obtain ⟨s₁,⟨A₁⟩⟩ := setup l h n j
  have m₀ : s₁.r ≤ r := A₁.same.trans (mul_le_of_le_one_right h.le
    (one_div_le_one_div_of_le one_pos (by exact_mod_cast l.property) |>.trans (by norm_num)))
  obtain ⟨K,hk,hi⟩ := t s₁.r s₁.disk.data.pos m₀
  obtain ⟨H,p₂,terms⟩ := Powers.weighted_windows s₁.disk.data.pos room pr j₀ δs
  refine ⟨s₁,A₁.same,K,H,hk,p₂,?_⟩
  have small : ∀ᶠ ρ in 𝓝[>] (0:ℝ), J*ρ ≤ 1 := by
    have z : Tendsto (fun ρ : ℝ => J*ρ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (a := (0:ℝ)) tendsto_id).const_mul J
    exact (z.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ a => le_of_lt a)
  filter_upwards [hi,f₁ r h b₂ D K R D₀ pr d,allow,make_room A₁ D R E Λ q κ,terms,small,
    Retained.budget_at s₁ D R E r,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds bg)]
    with ρ z ch su₀ su all sm sm₁ sm₂ b hb le
  obtain ⟨fit,ready⟩ := z
  obtain ⟨q₁,q₂,q₃,resp,trans,run,pick⟩ := ready b hb le
  obtain ⟨s₂,eq,k,w⟩ := retune s₁ (mul_pos po q₁)
  have rm := su _ q₁ q₂ _ k.le w
  have push : Pushes s₁ s₂ A₀ τ h D K R D₀ δ J ρ ((ρ*σ)*b) m Λ D₁ E q L₀ :=
    selected_feed h s₁ s₂ A₀ A₁ eq rm w (L₀ := L₀) hl fit q₂ q₃ ch su₀
  have path := guidance h ht hl hb fit iv resp trans run pick push
  have an := (mul_le_mul_of_nonneg_left q₂ j₀).trans sm
  exact ⟨q₁,q₂,q₃,s₂,eq,k,w,closed_prefix h hl ht q₁ eq q₃ an ch.lo ch.hi
    (eq.le.trans m₀) A₁.same (sm₁ _ q₁ q₂) room nn
    (grid s₁.disk.data.pos (m₀.trans b₃) q₁ (q₂.trans sm₂)) all path⟩

theorem four_estimates (hl : 2 ≤ l.val) (ht : 0 < τ)
    {μ : ℝ} (p : 0 < μ) (k : Strict l c) (room : Powers.Room l L₀)
    (link : c ≤ L₀*YMCS.Ward.Path.ratio l) (s : Smooth l τ μ c)
    (face : FaceTest l τ μ L₀) (cubic : Uniform l τ 3) (quartic : Uniform l τ 4) :
    ClosedDisk l τ L₀ :=
  close_disk hl ht room (selected_disk hl ht p k s face link cubic quartic)

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
