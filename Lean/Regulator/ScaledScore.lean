import ScaledTrial

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (s : 0 < ρ) (e : ρ ≤ 1) (L : Lift l M)


include s e
lemma low_derivative (hu : Box u) (hx : ∀ᶠ y in 𝓝 x, Box y)
    (i : Slot l M) {g : ℂ}
    (f : HasDerivAt (fun t => lowAt P (ρ • u) (bump (ρ • x) i t)) g 0) :
    HasDerivAt (fun t => lowAt (adjusted P L ρ) u (bump x i t)) (ρ⁻¹ • g) 0 := by
  have d : HasDerivAt (fun t : ℝ => ρ*t) ρ 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul ρ
  have t : HasDerivAt (fun t => lowAt P (ρ • u) (bump (ρ • x) i t)) g (ρ*0) := by simpa
  have k := (t.scomp 0 d).const_smul (ρ^2)⁻¹
  rw [smul_smul,show (ρ^2)⁻¹*ρ = ρ⁻¹ by field_simp] at k
  apply k.congr_of_eventuallyEq
  have a : Tendsto (bump x i) (𝓝 0) (𝓝 x) := by
    have q : Continuous (bump x i) := continuous_const.add (continuous_id.smul continuous_const)
    simpa [bump] using q.tendsto 0
  filter_upwards [a.eventually hx] with v hv
  rw [low_scale P u _ s e L hu hv,bump,smul_add,smul_smul]
  rfl

theorem score_scale (b : LocalScore W P) : LocalScore W (adjusted P L ρ) := by
  have t : Tendsto (fun z : Variables l M => ρ • z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:Variables l M))).const_smul ρ
  filter_upwards [t.eventually b,(continuous_fst.tendsto _).eventually boxes,
    (continuous_snd.tendsto _).eventually boxes.eventually_nhds] with z y hu hx
  obtain ⟨g,d,w⟩ := y
  refine ⟨fun i => ρ⁻¹ • g i,fun i => low_derivative P _ _ s e L hu hx i (d i),?_⟩
  intro i
  change evaluateReal (ρ⁻¹ • dilate ρ (P.force i)) (argument z.1 z.2) = _
  rw [radial_real s e _ _ (box_arg _ _ hu hx.self_of_nhds),← argument_scale]
  have f := w i
  simp only [Prod.smul_fst,Prod.smul_snd] at f
  rw [f,smul_add,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,← Complex.real_smul,
    inv_smul_smul₀ s.ne',smul_comm ρ⁻¹,smul_sum]
  exact congrArg (_ + ·) (congrArg (_ • ·) (sum_congr rfl fun j _ =>
    smul_comm _ _ _))

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
