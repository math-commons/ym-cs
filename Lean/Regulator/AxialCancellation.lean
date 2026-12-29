import AxialEquality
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

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

open YMCS.RootCount YMCS.PhysicalRows

variable {U₁ U₂ : Array l M} {R₁ R₂ R₃ : JointSource l M}
  {T₂ : Parameters}

variable {R₄ : JointSource l M} {F : LawIndex → JointSource l M}

variable {O : Op l M} {N₁ N₂ : YMCS.AnalyticHistory.Family (fine l M)}
  {D' : Domain (fine l M)} {Y₁ : Rows (fine l M)}

lemma positive_terms {a b c d : ℂ} (e : Complex.exp a = b * Complex.exp c * d) :
    a.re = Real.log ‖b‖ + c.re + Real.log ‖d‖ := by
  have h : b * Complex.exp c * d ≠ 0 := e ▸ Complex.exp_ne_zero _
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp h
  have j := (mul_ne_zero_iff.mp u).1
  rw [← Real.log_exp a.re,← Complex.norm_exp,e,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr u)
    (norm_ne_zero_iff.mpr v),norm_mul,Real.log_mul (norm_ne_zero_iff.mpr j)
    (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)),Complex.norm_exp,Real.log_exp]

lemma read_real (h : Represents B O t z k j N₁ R₁) :
    ∀ᶠ x in 𝓝 0, (val R₁ 0 x).re = Real.log ‖jac O z x‖ +
      (sumAt N₁ (angle O t z x)).re + Real.log ‖ratio k O z x * ratio j O z x‖ := by
  filter_upwards [same_empty h] with x e
  exact positive_terms e

theorem cancel (h : models B O t z k Y₁ F) :
    ∀ᶠ x in 𝓝 0, delta (fun i => val (F i) 0 x) = discrepancy Y₁ (angle O t z x) := by
  filter_upwards [read_real (h .signed),read_real (h .empty),read_real (h .paired)] with x a b c
  simp only [leftLevel,rightLevel,ratio_zero,conj_ratio,mul_one,norm_one,Real.log_one,
    norm_mul,RCLike.norm_conj] at a b c
  rw [← sq,Real.log_pow] at c
  simp only [delta,discrepancy,a,b,c]
  ring

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
