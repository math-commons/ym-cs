import GibbsRegulator
import DoubleApply
import SameAnalyticBall
import PositiveRead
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



open Forest.Repeated Combined

include gate cover core rep pr spec pos j c₀ a adm inc cap bound ready in
theorem positive_source (input : PatchLive J t d₀)
    (hu : ‖u‖ < d) (h₀ : ‖u‖ < d₀) (W : CoreForm E t u)
    (F : Field (fine l M) → ℝ) (nn : ∀ U, 0 ≤ F U)
    (e : J = fun U => (F U:ℂ))
    {L' : Type} {n : ℝ} (g : Conditioning.Cover (Free l M) L' n)
    (dst : ∀ i j, g.d i j = dist (anchor l M i) (anchor l M j)) :
    Gibbs.Density g (rateOut s₂) (T.δ/T.t)
      (physicalPacket W F T.t (T.δ/T.t)) := by
  have wz : ‖(0 : Slot l M → ℝ)‖ < d₀ := by simpa using c₀.1
  have nz : J (E.center (expPoint t u)) ≠ 0 := by
    obtain ⟨y,g,e⟩ := a u 0 (h₀.trans c₀.2.1) (wz.trans c₀.2.1)
    rw [center_readback gate cover core hu rep,← at_rest Y V t (scaleHigh s₂),← adm.inv g,← e]
    exact input.2 _ (y.trans_lt (max_lt h₀ wz))
  subst J
  exact packet_density W F T.tp (div_pos (T.tp.trans_le T.td) T.tp) nn
    (ratio_density gate cover core rep pr spec pos j c₀ a adm input.1 inc cap bound ready g dst hu h₀ W nz)

end
end YMCS.Torus.Vacuum.Slice.Continuation
