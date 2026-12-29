import AxialCost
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

/-- The common disk need not coincide with the physical cut. -/
theorem adjust {P : Parameters} (width : P.δ ≤ P.u) (e : P.t ≤ P.u/2)
    (k : β*P.t^2 = 1) (g : 1 ≤ q) (price : q ≤ YMCS.PhysicalRows.factor P.r P.C * β) :
    ∃ Q, YMCS.PhysicalRows.Setup P Q q := by
  have a := P.tp
  have r := P.rp
  have c := zero_lt_one.trans_le P.hc
  have d := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left width c.le) r.le).trans P.tiny
  have l : 2 * P.C * P.t / P.r ≤ 1/1048576 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ r.le) P.tiny
    linarith only [mul_le_mul_of_nonneg_left e c.le]
  have w : 2 * P.C * P.δ / P.r ≤ 1/4 := by
    rw [div_le_iff₀ r] at d ⊢
    linarith only [d,r]
  let Q : Parameters := ⟨P.t,P.r,P.t,P.δ,2*P.C,a,r,le_rfl,P.td,
    by linarith only [P.hc],l,w⟩
  have j : SourceRows.cost Q q ≤ 1/1048576 := by
    refine le_trans (b := SourceRows.cost Q (YMCS.PhysicalRows.factor P.r P.C * β)) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left price
        (zero_le_one.trans Q.hc)) (sq_nonneg _)
    · change 2 * P.C * (P.r^2 / (2097152*P.C) * β) * (P.t / P.r)^2 ≤ _
      field_simp
      linarith only [k]
  refine ⟨Q,rfl,rfl,rfl,rfl,g,?_,?_,rfl⟩
  · rw [← mul_div_assoc]
    change 2 * P.C * P.δ / P.r + SourceRows.cost Q q ≤ 1/4
    rw [show 2 * P.C * P.δ / P.r = 2 * (P.C*P.δ/P.r) by ring]
    linarith only [d,j]
  · rw [← mul_div_assoc]
    change 2 * P.C * P.t / P.r + SourceRows.cost Q q ≤ 1/524288
    linarith only [l,j]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
