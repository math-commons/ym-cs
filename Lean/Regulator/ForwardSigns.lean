import ForwardPrefix
import TripleIteration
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

lemma inverse_sign {T : Space2 l M →ₗ[ℝ] Space2 l M}
    (w : Moment (anchor l M) T r D) : 0 ≤ D := by
  have j : 0 < Fintype.card (Free l M) := by
    rw [free_count]
    exact add_pos_of_nonneg_of_pos (Nat.zero_le _) Fintype.card_pos
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp j
  have k := w i 0 1 (fun _ => by simp; positivity)
  simpa using k

lemma realized_signs (g : Realized B h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t G F) :
    1 ≤ R ∧ 0 ≤ D₀ ∧ 0 < δ₀ := by
  obtain ⟨_,P,L,_,_,_,mom,_,ref,_⟩ := g
  have _ := inverse_sign mom
  have _ := shell_pos l h
  refine ⟨ref.positive,le_trans ?_ ref.multiplier,ref.bound.1⟩
  unfold ScoreRows.Propagation.factor
  positivity

lemma next_signs (j : Next l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t v w) :
    1 ≤ R ∧ 0 ≤ D₀ ∧ 0 < δ₀ := by
  cases j with
  | integrate _ g => exact realized_signs (s₁ := s₁) g

lemma selected_signs (dsk : SelectedThree C₁ s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t
    μ Λ D₁ D₂ θ L₀ w₀) : 1 ≤ R ∧ 0 ≤ D₀ ∧ 0 < δ₀ := by
  obtain ⟨_,_,v,_,_,_,_,_,_,_,p,_,run⟩ := dsk 0
  have e : ((Real.sqrt (v⁻¹^2))⁻¹) ≤ v := by rw [Real.sqrt_sq (by positivity),inv_inv]
  obtain ⟨_,_,_,_,_,pr,_⟩ := run 1 (fun _ => 1) (v⁻¹^2) (by positivity) e
  exact next_signs (s₁ := s₁) (pr.2.2 0 Nat.zero_lt_one)

end Combined

end
end YMCS.Torus.Vacuum.Slice.Continuation
