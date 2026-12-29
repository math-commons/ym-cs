import UnnormalizedField
import PhysicalMaskReading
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
variable {B : Branch l M β τ A} {r₁ : ℝ} {hr : 0 ≤ r₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}
variable {G : JointSource l M}

variable {k : ℤ} {c : ℂ} {U : Field (fine l M)} {W : Field M}
    {O : Op l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}


variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ} {G₁ : JointSource l M}
    {D' : Domain (fine l M)}

open Comparison MeasureTheory YMCS.Vertices
variable {W₀ : Comparison.Window l M} {T : Parameters}
  {μ ν θ d₀ q₀ ξ : ℝ}
  (gate : Gate t) (cover : Covers t q d)
  (core : AtCore B P Q E q m H r D)
  (rep : ReadsCenter B t Y) (pr : P =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)

open YMCS.Occurrence YMCS.OutputRow TwoFields.Coarse Comparison.Window
variable [LinearOrder (Free l M)]
  (j : GoodKernel l q₀) (c₀ : Covers t q₀ d₀)
  (a : Preserves Y V L t (scaleHigh s₂))
  (adm : Slice.Admitted J) (ana : PatchAnalytic J t d₀)
  (inc : Unnormalized J Y V G t (scaleHigh s₂) τ T.t)
  (cap : T.δ < d₀ * scaleHigh s₂)
  (bound : TwoFields.Anchors s₂ (TwoFields.corners l M) ξ G)
  (ready : TwoFields.Coarse.Ready s₂ ξ T)


include gate cover core rep pr spec pos j c₀ a adm ana inc cap

omit [LinearOrder (Free l M)] in
theorem ratio_factor (hu : ‖u‖ < d) (h₀ : ‖u‖ < d₀) (W : CoreForm E t u)
    {X : Modes l M} (hx : X ∈ balls l M (T.δ/T.t)) :
    ratioWeight W J T.t X =
      J (E.center (expPoint t u)) * response G T.t u (atSource s₂ T X) := by
  have p := positive_high s₂
  have f := (div_lt_iff₀ p).mpr cap
  have b := high_ball p T.tp (div_pos (T.tp.trans_le T.td) p)
    (le_of_eq (div_mul_cancel₀ _ p.ne').symm) hx
  rw [ratio_read gate cover core rep pr spec pos hu W p T.tp,
    whole_source a gate j c₀ adm ana inc h₀ (b.trans_lt f)]
  exact congrArg (fun V => J V * _) (center_readback gate cover core hu rep).symm

include bound ready in
theorem exact_masks (hu : ‖u‖ < d) (h₀ : ‖u‖ < d₀) (W : CoreForm E t u)
    (D' : Finset (Free l M)) (h : Propagation.Box u) :
    (∫ X, ratioWeight W J T.t (active D' X) ∂YMCS.Conditioned.product volume (T.δ/T.t)) =
      J (E.center (expPoint t u)) * maskedActual s₂ T G u h D' := by
  rw [masked_read u h s₂ T G bound ready D' (fun x => response G T.t u (atSource s₂ T x))
    (fun _ k => (response_eq h k).symm),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [product_ae (l := l) (M := M) volume (div_pos (T.tp.trans_le T.td) T.tp)]
    with X x
  apply ratio_factor gate cover core rep pr spec pos j c₀ a adm ana inc cap hu h₀
  rw [← keep_value T X x D']
  exact kept T D' X

end
end YMCS.Torus.Vacuum.Slice.Continuation
