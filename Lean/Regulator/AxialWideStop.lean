import AxialPeriods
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

variable {D₄ d₃ A₃ d₄ : ℝ}

lemma on_rectangles (P C r ρ : ℝ) (h : 0 < μ) :
    ∀ᶠ R : ℕ in atTop, ∀ M : Shape, Forest.count M ≤ P * (R:ℝ)^3 →
      Forest.Fold.surcharge C r ρ μ M R ≤ 1/8 := by
  let G := Forest.Fold.amplitude C r ρ
  have a := (Real.summable_pow_mul_exp_neg_nat_mul 3 h).tendsto_atTop_zero
  have k := (a.mul_const (P * |G| * r^2)).eventually
    (gt_mem_nhds (show 0*(P*|G| * r^2) < 1/8 by norm_num))
  filter_upwards [k] with R z
  intro M u
  change Forest.count M * (Real.exp (-(μ*R))*G*r^2) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self G) (Real.exp_pos _).le)
    (sq_nonneg r)) (Forest.count_pos M).le).trans ?_
  refine (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤
    Real.exp (-(μ*R))*|G| * r^2)).trans ?_
  refine le_trans (le_of_eq ?_) z.le
  rw [neg_mul]
  ring

theorem ready_shape (P C₃ T₀ r t : ℝ) (h : 0 < μ) :
    ∀ᶠ R : ℕ in atTop, ∀ M : Shape, roomier M R → Forest.count M ≤ P * (R:ℝ)^3 →
      Periods C₃ r t μ (1/8) M ∧ Forest.Fold.surcharge T₀ r (t/2) μ M R ≤ 1/8 := by
  filter_upwards [on_rectangles P C₃ r (t/2) h,on_rectangles P T₀ r (t/2) h,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3/μ))] with R a b c
  intro M w e
  exact ⟨⟨R,w,(div_le_iff₀' h).mp c,a M e⟩,b M e⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
