import AxialAtRest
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

lemma split_response (h : Represents B O t z k j N₁ R₁) (b : ℝ) :
    ∀ᶠ x in 𝓝 0, response R₁ b 0 x =
      Complex.exp (tollAt B O z b x) * response R₁ 0 0 x := by
  filter_upwards [h] with x e
  rw [e b,e 0,commonTerm,commonTerm,show tollAt B O z 0 x = 0 by simp [tollAt]]
  simp only [Complex.ofReal_zero,Complex.exp_zero,one_mul,mul_assoc]

lemma real_weight (h : Represents B O t z k j N₁ R₁) (b : ℝ) :
    ∀ᶠ x in 𝓝 0, weight R₁ b x = tollAt B O z b x := by
  filter_upwards [split_response h b] with x e
  have u := congrArg (fun y : ℂ => ‖y‖) e
  change ‖Complex.exp (val R₁ b x)‖ =
    ‖Complex.exp (tollAt B O z b x) * Complex.exp (val R₁ 0 x)‖ at u
  rw [norm_mul,Complex.norm_exp,Complex.norm_exp,Complex.norm_exp,
    Complex.ofReal_re,← Real.exp_add,Real.exp_injective.eq_iff] at u
  rw [weight,Complex.sub_re,u,add_sub_cancel_right]

lemma match_weight {k' j' : ℤ} (h : Represents B O t z k j N₁ R₁)
    (f : Represents B O t z k' j' N₂ R₂) (b : ℝ) :
    equality R₁ R₂ b := by
  filter_upwards [real_weight h b,split_response f b] with x e u
  rw [e,Complex.exp_add,u]
  rfl

lemma same_empty (h : Represents B O t z k j N₁ R₁) :
    ∀ᶠ x in 𝓝 0, response R₁ 0 0 x = jac O z x *
      Complex.exp (sumAt N₁ (angle O t z x)) * (ratio k O z x * ratio j O z x) := by
  filter_upwards [h] with x e
  rw [e,commonTerm,show tollAt B O z 0 x = 0 by simp [tollAt]]
  simp

def models (B : Branch l M β τ A) (O : Op l M) (t z : ℝ) (k : ℤ)
    (Y : Rows (fine l M)) (F : LawIndex → JointSource l M) :=
  ∀ i, Represents B O t z (leftLevel k i) (rightLevel k i) (Y i) (F i)

lemma conj_ratio (k : ℤ) (O : Op l M) (z : ℝ) (x : Slot l M → ℝ) :
    ratio (-k) O z x = conj (ratio k O z x) := by
  simp [ratio,det_negative]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
