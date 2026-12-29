import AxialRepatch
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

def Inside (t b r : ℝ) := ∀ {M : Shape} {V : Field M}, V ∈ patch M t b → Small r V

open scoped Matrix.Norms.L2Operator in
lemma inside (ht : 0 < t) (p : 0 < r) (ha : 0 < a) :
    ∃ b, 0 < b ∧ b ≤ a ∧ Inside t b r := by
  obtain ⟨δ,h,g⟩ := Metric.eventually_nhds_iff.mp
    (Angular.put_limit.eventually (Metric.ball_mem_nhds _ p))
  refine ⟨min a (δ/t),lt_min ha (div_pos h ht),min_le_left _ _,?_⟩
  rintro M V ⟨x,w,rfl⟩ i
  have u : ‖x‖ ≤ δ/t := (show ‖x‖ ≤ min a (δ/t) by simpa using w).trans (min_le_right _ _)
  change op.d (Angular.put (atField (t/2) x i)) 1 < r
  rw [deq]
  apply g
  rw [dist_zero_right]
  apply (pi_norm_lt_iff h).mpr
  intro j
  change ‖(t/2) * x (i,j)‖ < δ
  rw [norm_mul,Real.norm_of_nonneg (half_pos ht).le]
  have k := (le_div_iff₀ ht).mp ((norm_le_pi_norm _ _).trans u : ‖x (i,j)‖ ≤ δ/t)
  linarith only [h,k]

/-- All these choices precede the shape, terminal coupling and depth. -/
structure Reserve (t a b c r : ℝ) (s₂ : Scale l m₁ H₁) (ε : ℝ) : Prop where
  room : Forest.Fold.Room (t/2) a r
  patch : Inside t b r
  stays : b ≤ a
  live : 0 < c
  strict : c < b
  scale : 0 < ε
  cut : ε ≤ c * scaleHigh s₂

theorem reserve (s₂ : Scale l m₁ H₁) (ht : 0 < t) (ha : 0 < a) (e : 0 < ε) :
    ∃ b c r ε', ε' ≤ ε ∧ Reserve t a b c r s₂ ε' := by
  obtain ⟨r,h⟩ := Forest.Fold.rooms (half_pos ht) ha
  obtain ⟨b,k,j,m⟩ := inside ht h.width ha
  exact ⟨b,b/2,r,min ε (b/2*scaleHigh s₂),min_le_left _ _,h,m,j,half_pos k,
    half_lt_self k,lt_min e (mul_pos (half_pos k) (positive_high s₂)),min_le_right _ _⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
