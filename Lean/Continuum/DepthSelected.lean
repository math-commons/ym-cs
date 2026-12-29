import SelectedThree
import DepthSources

/-! Strengthening of SelectedThree from the YM3-CS checkout at 3e0e664.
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

def TrialSelected (C₁ : ℝ) (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart)
    (τ : ℝ) (h : 0 < r) (D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ L₀ : ℝ) (w₀ : ℕ) :=
  ∀ k : ℤ,
    let L := addAll s₁ r θ C₁ k
    let T := Propagation.Assembly.Moving.Sequence.target l s₂.r w₀ 0 L
    ∃ a d ε C₂ C₃, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < a ∧ a < d ∧ d < 1 ∧ 0 < ε ∧ ε ≤ a * scaleHigh s₂ ∧
    ∀ (n : ℕ) (M : Shape) (β : ℝ), 0 < β → (Real.sqrt β)⁻¹ ≤ ε →
    ∃ (z : ℕ → Level) (S W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z ∧
      (∀ i < n, Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ
        (z i) (z (i+1)) (S i) (W i)) ∧
      (∀ i < n, Powers.Local l s₁.r L₀ (S i)) ∧
      Propagation.Assembly.Moving.Sequence.Cut ε n z (fun _ => ε) ∧
      ∀ cuts, Propagation.Assembly.Moving.Sequence.Cut ε n z cuts →
        TrialDescription s₁ s₂ R K t a d τ cuts k L T C₂ C₃ n w₀ z W

include ht hl upper ds ang lo eq rate dr budget in
theorem select_trials (tune : Tuned R D₀ K ρ δ₀)
    (room : Powers.Room l L₀)
    (gr : ∀ k : ℤ, Grid l s₁.disk.data.pos t k (k.natAbs*C₁))
    (all : EveryWindow l s₁.r R J₀ δ₀ ρ (Powers.input s₁.r L₀ w₀) (Powers.rate l w₀) w₀)
    (run : Guided s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ L₀) :
    TrialSelected C₁ s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ L₀ w₀ := by
  intro k L T
  have f := trial_sources (h := h) ht hl upper ds ang lo eq rate dr budget gr (k := k)
    all A₀ tune μ D₁
  obtain ⟨a,d,ε,C₂,C₃,h₂,h₃,p,g,b,w,y,z⟩ := f
  refine ⟨a,d,ε,C₂,C₃,h₂,h₃,p,g,b,w,y,?_⟩
  intro n M β h₀ k
  obtain ⟨C,A,G,v,r₀,e,edges⟩ := run n M β h₀
  obtain ⟨S,W,c,j,u⟩ := select_maps h room eq edges
  have b₁ : temperature (v n) ≤ ε := by rw [e]; exact k
  have p₁ : 0 < (v n).coupling := by rw [e]; exact h₀
  exact ⟨v,S,W,by rw [e],by rw [e],r₀,c,j,cut_exists h r₀ p₁ (le_min b₁ b₁),
    z r₀ c (u _) b₁⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
