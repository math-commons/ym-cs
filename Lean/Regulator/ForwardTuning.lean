import ForwardSigns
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


open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {a : ℝ} {w₀ : ℕ} {G : Dens (fine l M)} {F : Dens M} {z₀ : ℕ → Level}

lemma tuning_again (u : 1 ≤ R) (v : 0 ≤ D₀) (y : 0 < δ₀) (K J σ b : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Tuned R D₀ K ρ δ₀ ∧ J*((ρ*σ)*b) ≤ 1 := by
  have a := YMCS.ClassicalTail.tune (by linarith : 0 < 3*R) v (le_max_right K (2*(3*R)))
  have w : ∀ᶠ ρ in 𝓝 (0:ℝ), R*ρ ≤ δ₀/2 :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (ge_mem_nhds (by simpa using half_pos y))
  have g : ∀ᶠ ρ in 𝓝 (0:ℝ), J*((ρ*σ)*b) ≤ 1 :=
    (show Continuous (fun ρ : ℝ => J*((ρ*σ)*b)) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simp))
  filter_upwards [a,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    w.filter_mono nhdsWithin_le_nhds,g.filter_mono nhdsWithin_le_nhds] with ρ k h z i
  exact ⟨⟨k,h,z⟩,i⟩

/-- Choose the common radius while the parameter is still free.
The signs needed to do so follow from the one-step witness. -/
theorem tuned_three (input : ThreeDisk l τ L₀) :
    ∃ (s₁ s₂ : Scale l 1 1) (C₁ : ℝ) (A₀ : Frame.Chart) (r : ℝ) (h : 0 < r)
      (D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ : ℝ) (w₀ : ℕ),
      Tuned R D₀ K ρ δ₀ ∧ Gate t ∧
      SelectedThree C₁ s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ L₀ w₀ := by
  obtain ⟨C₁,_,A₀,α,D,J,δ,m,Λ,D₁,E,q,p,g⟩ := input
  obtain ⟨R,D₀,σ,b₀,κ,_,b,_,f⟩ := g α p le_rfl
  obtain ⟨s₁,_,K,H,_,_,z⟩ := f 1 1 zero_lt_one zero_lt_one
  obtain ⟨_,e₀⟩ := z.exists
  obtain ⟨_,_,_,_,_,_,_,first⟩ := e₀ b₀ b le_rfl
  obtain ⟨pr,d,δp⟩ := selected_signs first
  obtain ⟨ρ,e,v,u⟩ := (z.and (tuning_again pr d δp K J σ b₀)).exists
  obtain ⟨_,_,disk,s₂,_,_,_,sel⟩ := e b₀ b le_rfl
  exact ⟨s₁,s₂,C₁,A₀,α,p,D,K,R,D₀,δ,J,ρ,_,m,Λ,D₁,E,q,H,v,admits_gate disk u,sel⟩

end Combined

end
end YMCS.Torus.Vacuum.Slice.Continuation
