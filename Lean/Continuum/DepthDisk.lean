import ThreeDisk
import DepthSelected

/-! Strengthening of ThreeDisk from the YM3-CS checkout at 3e0e664.
The additional conclusions keep the witnesses for comparing depths. -/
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
variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : ∀ k : ℤ, Grid l s₁.disk.data.pos t k (k.natAbs*C₁)) (p : 0 ≤ T₀)

open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {a : ℝ} {w₀ : ℕ}

def TrialDisk (l : ℕ+) (τ L₀ : ℝ) :=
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
        TrialSelected C₁ s₁ s₂ A₀ τ h D K R D₀ δ J ρ t m Λ D₁ E q L₀ H

theorem trial_disk (hl : 2 ≤ l.val) (ht : 0 < τ) (room : Powers.Room l L₀)
    (f : SelectedDisk l τ L₀) : TrialDisk l τ L₀ := by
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
  obtain ⟨s₁,⟨A₁⟩⟩ := Moving.setup l h n j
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
  filter_upwards [hi,f₁ r h b₂ D K R D₀ pr d,allow,Moving.make_room A₁ D R E Λ q κ,terms,small,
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
  exact ⟨q₁,q₂,q₃,s₂,eq,k,w,select_trials ht hl ch.top q₃ an ch.lo eq
    (eq.le.trans m₀) A₁.same (sm₁ _ q₁ q₂)
    ⟨ch.ready,fit.2.2.2.2.1,fit.2.2.2.2.2.1⟩ room
    (grid s₁.disk.data.pos (m₀.trans b₃) q₁ (q₂.trans sm₂)) all path⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
