import AxialFlat
import AxialTilt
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

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

open Forest (ph ph_mul ph_positive norm_ph ph_log ph_exp align aligned direction Sector)
open scoped ComplexOrder
variable {S₀ γ : ℝ}

/-- The phase threshold depends on the fixed reporting shape and level.
The exponential period term is evaluated with the full signed row cost. -/
structure Cap (M : Shape) (k : ℤ) (T₀ r t μ S₀ : ℝ) : Prop where
  low : 0 < S₀
  det : ∀ U : Field M, energy U ≤ S₀ → 3/4 ≤ (ph (determinant k U)).re
  small : ∃ R, roomier M R ∧ Forest.Fold.responseCost T₀ r (t/2) μ * S₀ +
    Forest.Fold.surcharge T₀ r (t/2) μ M R ≤ 1/4

lemma make_cap (k : ℤ) (h : 0 < γ) (u : roomier M m₀)
    (w : Forest.Fold.surcharge T₀ r (t/2) μ M m₀ ≤ 1/8) :
    ∃ S₀, Cap M k T₀ r t μ S₀ ∧ 2*S₀ ≤ γ := by
  obtain ⟨δ,p,j⟩ := det_cap M k
  let D := Forest.Fold.responseCost T₀ r (t/2) μ
  let S₀ := min δ (min (γ/2) ((1/8)/(|D|+1)))
  have a : 0 < S₀ := by unfold S₀; positivity
  have y : S₀ ≤ γ/2 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨S₀,⟨a,fun U e => j U (e.trans (min_le_left _ _)),m₀,u,?_⟩,by linarith only [y]⟩
  have m := (le_div_iff₀ (show 0 < |D|+1 by positivity)).mp
    (show S₀ ≤ (1/8)/(|D|+1) from (min_le_right _ _).trans (min_le_right _ _))
  exact (add_le_add (show D*S₀ ≤ 1/8 by
    linarith only [m,a,mul_le_mul_of_nonneg_right (le_abs_self D) a.le]) w).trans
      (by norm_num)

lemma Cap.row {F : YMCS.AnalyticHistory.Family M} {y : 0 < μ} {V : Field M}
    (cap : Cap M k T₀ r t μ S₀) (room : Forest.Fold.Room (t/2) a r)
    (hi : a ≤ 1) (f : RealStored y (t/2) T₀ F) (h : Small r V) (v : energy V ≤ S₀) :
    ‖sumAt F (Forest.Fold.logAngles (t/2) V)‖ ≤ 1/4 := by
  obtain ⟨R,u,w⟩ := cap.small
  have n := (YMCS.SpatialCost.nonneg _ _).trans (f.1.1 0)
  have x := Forest.Fold.row_energy room zero_lt_one hi n
    (show RealStored y (t/2) (T₀/1) F by simpa using f) h u
  rw [one_mul] at x
  exact x.trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left v (Forest.Fold.price_nn n r _ y)) _).trans w)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
