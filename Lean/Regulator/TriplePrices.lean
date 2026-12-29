import TripleRule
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

def ceiling (f : LawIndex → ℝ) :=
  max 0 (max (f .signed) (max (f .empty) (f .paired)))

lemma below (f : LawIndex → ℝ) (i : LawIndex) : f i ≤ ceiling f := by
  unfold ceiling
  refine le_max_of_le_right ?_
  cases i
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

def fixedAll (s : Scale l m H) (k : ℤ) (R K : ℝ) :=
  ceiling fun i => fixed s (leftLevel k i) (rightLevel k i) R K

def term (s : Scale l m H) (C₁ : ℝ) (k : ℤ) := localCost s k + k.natAbs*C₁

def addAll (s : Scale l m H) (r θ C₁ : ℝ) (k : ℤ) :=
  ceiling fun i => hessianCost l r θ +
    (term s C₁ (leftLevel k i) + term s C₁ (rightLevel k i))

theorem triple_price {H₀ : YMCS.AnalyticHistory.Family M}
    (a : Eligible s₂.disk.data.pos t (hessianCost l r θ) H₀)
    (pay : ∀ j, ∃ Y, Eligible s₂.disk.data.pos t (term s₁ C₁ j) Y ∧ Desired B t j Y)
    (k : ℤ) (i : LawIndex) :
    ∃ Y, Payment B t (leftLevel k i) (rightLevel k i) Y ∧
      Eligible s₂.disk.data.pos t (addAll s₁ r θ C₁ k) (H₀+Y) := by
  obtain ⟨X,a₁,u⟩ := pay (leftLevel k i)
  obtain ⟨Y,a₂,v⟩ := pay (rightLevel k i)
  have a₃ := Retained.ratio_add _ a (Retained.ratio_add _ a₁ a₂)
  refine ⟨X+Y,both_pay u v,fun x => (a₃.1 x).trans ?_,a₃.2⟩
  unfold addAll
  exact below (fun i => hessianCost l r θ +
    (term s₁ C₁ (leftLevel k i) + term s₁ C₁ (rightLevel k i))) i

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
