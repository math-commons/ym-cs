import CommonAnalytic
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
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


def wholeMix (s : Scale l m H) (G : JointSource l M) (T : Parameters)
    (u : AngleSlot M → ℝ) :=
  Complex.exp (YMCS.RootSplit.zeta (YMCS.RootSplit.common
    (fun i D => evaluateReal (pieces s T G i D) u)) univ)

theorem whole_mix (h : ‖u‖ < 1) : ContDiffAt ℝ ω (wholeMix s₂ G T) u := by
  exact (ContDiffAt.sum fun _ _ =>
    ContDiffAt.sum fun _ _ => (analytic_eval _ h).div_const _).cexp

include bound ready in
theorem mix_eq (hu : Propagation.Box u) : wholeMix s₂ G T u = mixIntegral s₂ T G u hu :=
  YMCS.RootSplit.primitive (mask_actual u hu s₂ T G bound ready) univ

include gate cover core rep j c₀ a in
omit [LinearOrder (Free l M)] in
theorem model_regular (hu : ‖u‖ < d) (h : ‖u‖ < d₀) (W : CoreForm E t u) :
    ContDiffAt ℝ ω (modelFactor E t T) u := by
  have hd := analytic_hessian gate cover core hu
  have p : 0 < LinearMap.det (hessAt E (angleInput t u)) := by
    rw [← op_model gate cover core hu W]
    exact Angular.determinant_pos W
  have z : ‖(0 : Slot l M → ℝ)‖ < d₀ := by simpa using c₀.1
  have v := pushed_distance a gate j c₀ contDiffAt_id contDiffAt_const h z
  simp only [id_eq,at_rest] at v
  have f : ContDiffAt ℝ ω (fun y =>
      distance l M (E.center (expPoint t y)) (expPoint t y)) u := by
    apply v.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hu)] with y hy
    rw [center_readback gate cover core hy rep]
  unfold modelFactor
  simp only [normalized_kernel]
  exact ((contDiffAt_const.mul (contDiffAt_const.mul
    ((hd.sqrt p.ne').inv (Real.sqrt_pos.mpr p).ne'))).mul contDiffAt_const).mul
    ((contDiffAt_const.mul f).neg.exp.div_const _)

end
end YMCS.Torus.Vacuum.Slice.Continuation
