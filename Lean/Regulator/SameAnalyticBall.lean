import MixedRegularity
import ClosedDomains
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

variable (win : Returns E W₀ t b T.t T.δ)
    (width : d₀ ≤ b) (margin : b < d)


def PatchLive {M : Shape} (J : Field M → ℂ) (t d : ℝ) :=
  PatchAnalytic J t d ∧ ∀ u, ‖u‖ < d → J (expPoint t u) ≠ 0

include gate cover core rep pr spec pos j c₀ a adm inc cap bound ready win width margin

theorem exact_output (input : PatchAnalytic J t d₀) (h : ‖u‖ < d₀) :
    W₀.cut.applyK (heat τ T.t) J (expPoint t u) =
      (modelFactor E t T u:ℂ) * J (readCenter Y t u) * wholeMix s₂ G T u := by
  obtain ⟨W⟩ := win.forms _ (h.le.trans width)
  have hu := (h.trans_le width).trans margin
  have hw := unit_box (h.trans c₀.2.1).le
  rw [cut_mixed gate cover core rep pr spec pos j c₀ a adm input inc cap bound ready
    hu h W (win.cut _ (h.le.trans width) W).1 hw,model_eq gate cover core hu W,
    ← center_readback gate cover core hu rep,mix_eq bound ready hw]

theorem live_output (input : PatchLive J t d₀) :
    PatchLive (W₀.cut.applyK (heat τ T.t) J) t d₀ := by
  have fact := fun {v} (hv : ‖v‖ < d₀) => exact_output gate cover core rep pr spec pos
    j c₀ a adm inc cap bound ready win width margin input.1 hv
  have wz : ‖(0 : Slot l M → ℝ)‖ < d₀ := by simpa using c₀.1
  constructor
  · intro v hv
    have hv₀ := (hv.trans_le width).trans margin
    obtain ⟨W⟩ := win.forms _ (hv.le.trans width)
    have f := model_regular (T := T) gate cover core rep j c₀ a hv₀ hv W
    have g := pushed_at a c₀.2.1 adm input.1 contDiffAt_id contDiffAt_const hv wz
    simp only [id_eq,at_rest] at g
    apply (((Germ.cx f).mul g).mul
      (whole_mix (s₂ := s₂) (G := G) (T := T) (hv.trans c₀.2.1))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with x hx
    exact fact hx
  intro v hv
  obtain ⟨W⟩ := win.forms _ (hv.le.trans width)
  rw [fact hv,model_eq gate cover core ((hv.trans_le width).trans margin) W]
  have h := common_pos W volume T.tp (div_pos (T.tp.trans_le T.td) T.tp)
  refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') ?_) (Complex.exp_ne_zero _)
  obtain ⟨y,g,e⟩ := a v 0 (hv.trans c₀.2.1) (wz.trans c₀.2.1)
  rw [← at_rest Y V t (scaleHigh s₂),← adm.inv g,← e]
  exact input.2 _ (y.trans_lt (max_lt hv wz))

end
end YMCS.Torus.Vacuum.Slice.Continuation
