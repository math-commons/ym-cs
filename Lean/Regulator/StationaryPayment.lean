import HistoryHessian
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

open YMCS.Ward
variable {H₀ H₁' H₂ N' : YMCS.AnalyticHistory.Family M}
    {L₀ : ℝ} {G₀ : JointSource l M}

variable (hb : 0 < β) (step : β*T.t^2 = (l.val:ℝ)) (upper : 0 < Λ)
    (density : DensityGerm A J k c t N)
    (feed : RepresentsFeed B t (scaleHigh s₂) k V S G N)
    (hess : HessianGerm B t Λ H₀) (jump₀ : Retained.Desired B t k H₂)


include gate cover core rep pr hb step upper density feed bound hess jump₀ in
omit [LinearOrder (Free l M)] in
theorem stationary_payment :
    ∀ᶠ U in 𝓝 (1:Field M), ∀ hu : Propagation.Box (Link.angular (t/2) U),
      let u := Link.angular (t/2) U
      (modelFactor E t T u:ℂ) * J (readCenter Y t u) =
        (commonUnit l M τ Λ T:ℂ) * c * Complex.exp (-(B.output U:ℂ)) * determinant k U *
          Complex.exp (oldAt S N (unitPoint u hu)) * Complex.exp (sumAt (H₀+H₂) u) := by
  have k₀ := on_germ hb T.tp step gate rep density feed
  have g := angle_tends (M := M) (half_pos gate.pos)
  filter_upwards [price_germ (T := T) gate cover core pr hess,jump₀,g.eventually k₀,
    g.eventually (center_agrees rep),g.eventually ((enter_limit M t).eventually Propagation.boxes),
    exp_recovers gate] with U f j e a w r hu
  obtain ⟨W,p,f₀⟩ := f
  have y := (e hu).self_of_nhds
  have z := (a w).trans (congrArg B.center ((gate.reads hu).trans r))
  rw [moved_zero,response_rest bound hu,mul_one,z] at y
  have q₁ : sumAt (H₀+H₂) (Link.angular (t/2) U) =
      sumAt H₀ (Link.angular (t/2) U) + sumAt H₂ (Link.angular (t/2) U) := by
    simp only [sumAt,Pi.add_apply,← Scalar.read _ _ hu,map_add,sum_add_distrib]
  have b := common_weight (J := J) (c := c * determinant k (B.center U)) T W hb step upper
    (v := sumAt H₀ (Link.angular (t/2) U)) (w := oldAt S N (unitPoint _ hu)) p
    (by rw [y,Complex.exp_add]; ring)
  dsimp only
  rw [f₀,z,b,q₁,Complex.exp_add,Complex.exp_add,← j.2.2]
  unfold Branch.output
  ring

end
end YMCS.Torus.Vacuum.Slice.Continuation
