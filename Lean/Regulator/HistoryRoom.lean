import PositiveHistory
import FrameLower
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

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {α₀ : ℝ} {ha : 0 < α₀} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {m₂ : ℕ} {r₀ c₀ t₀ η ρ₁ y₁ B₀ C₀ R₀ L₁ r₁ : ℝ}

theorem reserve_for (s₂ : Scale l m₁ H₁) (ht : 0 < t) (ha : 0 < a) (e : 0 < ε)
    (j : 0 < η) (v : 0 < r₀) :
    ∃ b c r ε', ε' ≤ ε ∧ Reserve t a b c r s₂ ε' ∧ Inside t b η ∧ Inside t b r₀ := by
  obtain ⟨r,h⟩ := Forest.Fold.rooms (half_pos ht) ha
  obtain ⟨b,k,u,m⟩ := inside ht (lt_min h.width (lt_min j v)) ha
  refine ⟨b,b/2,r,min ε (b/2*scaleHigh s₂),min_le_left _ _,
    ⟨h,?_,u,half_pos k,half_lt_self k,lt_min e (mul_pos (half_pos k)
      (positive_high s₂)),min_le_right _ _⟩,?_,?_⟩
  · exact fun p i => (m p i).trans_le (min_le_left _ _)
  · exact fun p i => (m p i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · exact fun p i => (m p i).trans_le ((min_le_right _ _).trans (min_le_right _ _))

lemma curvature_room (p : 0 < r₀) :
    ∃ c₀ t₀ : ℝ, 0 < c₀ ∧ 0 < t₀ ∧ t₀+2*c₀^2 ≤ r₀ ∧ t₀+2*c₀^2 ≤ 1 := by
  let u := min r₀ 1
  have g : 0 < u := lt_min p zero_lt_one
  have j : 0 < u/2 := by positivity
  refine ⟨Real.sqrt u/2,u/2,by positivity,j,?_⟩
  have f : u/2+2*(Real.sqrt u/2)^2 = u := by
    rw [div_pow,Real.sq_sqrt g.le]
    ring
  rw [f]
  exact ⟨min_le_left _ _,min_le_right _ _⟩

lemma raise_price {F : Field M → ℝ} (g : 0 ≤ F 1)
    (q : Forest.LinkBall F β C₀ t) (e : C₀ ≤ L₁) : Forest.LinkBall F β L₁ t := by
  have w := mul_le_mul_of_nonneg_right e (Forest.count_pos M).le
  constructor
  · exact fun U y => (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg w)) g).trans (q.inside U y)
  · exact fun U y => (q.upper U y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr w) g) (Real.exp_pos _).le)

theorem Schedule.raise_price (plan : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')
    (q : Schedule.every (BallTest C₀ c₀ t₀) plan) (e : C₀ ≤ L₁) :
    Schedule.every (BallTest L₁ c₀ t₀) plan := by
  induction plan with
  | start => intro j; omega
  | next past a p w s m tag ih =>
    have u := Schedule.next past a p w s m tag
    have y := u.run.forget.realized.1.canonical.2.1 1
    exact ⟨ih q.1,fun j => ⟨(q.2 j).1,Axial.raise_price y.left (q.2 j).2.1 e,
      Axial.raise_price y.right (q.2 j).2.2 e⟩⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
