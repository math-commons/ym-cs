import GibbsJoint
import WholeMasks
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



omit [LinearOrder (Free l M)] in
lemma box_balls (X : Modes l M) :
    X ∈ Gibbs.box (Free l M) R ↔ X ∈ balls l M R := by
  simp [Gibbs.box,balls]

open TwoFields
include bound ready in
lemma joint_norm_value (h : Propagation.Box u)
    {X : Modes l M} (hx : X ∈ Gibbs.box (Free l M) (T.δ/T.t)) :
    ‖response G T.t u (atSource s₂ T X)‖ =
      Real.exp (Gibbs.exponent (TwoFields.input s₂ (corners l M) G) T
        (factors s₂ (corners l M) (Conversion.coord (unitPoint u h))) X) := by
  have y : ∀ i, ‖X i‖ ≤ T.δ/T.t := (box_balls X).mp hx
  have g := atSource_small s₂ T X y ready.toTuning
  rw [Gibbs.physical hx,Gibbs.actualLog,full_exponent s₂ _ G bound ready.toTuning
    (Conversion.coord (unitPoint u h)) (fun _ => (unitPoint u h).le _) X y,response_eq h g,Complex.norm_exp]
  rfl

variable {L' : Type} {n : ℝ} (geo₀ : Conditioning.Cover (Free l M) L' n)
  (distances : ∀ i j, geo₀.d i j = dist (anchor l M i) (anchor l M j))

include gate cover core rep pr spec pos j c₀ a adm ana inc cap bound ready distances in
/-- Specialize the single-site inequalities to an actual displaced
integrand via the whole-product source theorem. -/
theorem ratio_density (hu : ‖u‖ < d) (h₀ : ‖u‖ < d₀) (W : CoreForm E t u)
    (nz : J (E.center (expPoint t u)) ≠ 0) :
    Gibbs.Density geo₀ (rateOut s₂) (T.δ/T.t) (fun X => ‖ratioWeight W J T.t X‖) := by
  have h := unit_box (hu.trans cover.2.1).le
  have z := conditioned s₂ (corners l M) G geo₀ bound ready.toTuning
    (Conversion.coord (unitPoint u h)) (fun _ => (unitPoint u h).le _) distances
  have y := tighter s₂ (corners l M) G geo₀ bound ready.toTuning
    (Conversion.coord (unitPoint u h)) (fun _ => (unitPoint u h).le _) distances
  refine ⟨_,_,z,y,_,norm_pos_iff.mpr nz,?_⟩
  intro X hx
  change ‖ratioWeight W J T.t X‖ = _
  rw [ratio_factor gate cover core rep pr spec pos j c₀ a adm ana inc cap hu h₀ W
    ((box_balls X).mp hx),norm_mul,joint_norm_value bound ready h hx]

end
end YMCS.Torus.Vacuum.Slice.Continuation
