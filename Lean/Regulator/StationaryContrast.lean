import LossTerms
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

def modulusLog (k j : ℤ) (U : Field M) := Real.log ‖detPair k j U‖

theorem payment_real {Y : YMCS.AnalyticHistory.Family M}
    (a : Payment B t k j Y) (p : 0 < t) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ),
      (sumAt Y u).re =
        modulusLog k j (B.center (expPoint t u)) - modulusLog k j (expPoint t u) := by
  filter_upwards [(exp_tends M t).eventually (a.and (pair_nz M k j)),angular_inverse p,
    Propagation.boxes] with u b y hu
  obtain ⟨e,h⟩ := b
  rw [y] at e
  rw [modulusLog,modulusLog,← e hu,norm_mul,Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr h) (Real.exp_pos _).ne',Real.log_exp]
  ring

lemma det_cancel (k : ℤ) (U : Field M) :
    modulusLog k 0 U - (modulusLog 0 0 U + modulusLog k (-k) U) / 2 = 0 :=
  bare_delta k U

theorem stationary_contrast {H₀ : YMCS.AnalyticHistory.Family M}
    (p : 0 < t) (k : ℤ) (Y : Rows M)
    (pay : ∀ i, Payment B t (leftLevel k i) (rightLevel k i) (Y i)) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ),
      discrepancy (fun i => H₀ + Y i) u = 0 := by
  filter_upwards [payment_real (pay .signed) p,payment_real (pay .empty) p,
    payment_real (pay .paired) p,Propagation.boxes] with u a b c hu
  have e (i) : sumAt (H₀ + Y i) u = sumAt H₀ u + sumAt (Y i) u := by
    simp only [sumAt,Pi.add_apply,← Scalar.read _ _ hu,map_add,sum_add_distrib]
  simp only [discrepancy,delta,e,Complex.add_re,a,b,c,leftLevel,rightLevel]
  linarith only [det_cancel k (expPoint t u),det_cancel k (B.center (expPoint t u))]

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
