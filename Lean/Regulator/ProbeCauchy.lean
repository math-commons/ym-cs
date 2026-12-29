import MixedPrice
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
/-!
Cauchy estimate for a germ in a fixed number of probe variables.
The extension only has to agree on a real germ whose size may depend on the history.
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {p : ℕ} {r B : ℝ}

lemma cauchy (p : ℕ) (hr : 0 < r) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {H : (Fin p → ℂ) → V}
    (ha : AnalyticOnNhd ℂ H (ball 0 ((p+1:ℝ)*r)))
    (hb : ∀ z ∈ ball 0 ((p+1:ℝ)*r), ‖H z‖ ≤ B) :
    ‖iteratedFDeriv ℂ p H 0‖ ≤ B * (2/r)^p := by
  suffices ∀ (q : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      {G : (Fin p → ℂ) → V} {M : ℝ},
      AnalyticOnNhd ℂ G (ball 0 ((q+1:ℝ)*r)) →
      (∀ z ∈ ball 0 ((q+1:ℝ)*r), ‖G z‖ ≤ M) →
      ‖iteratedFDeriv ℂ q G 0‖ ≤ M * (2/r)^q from this p ha hb
  intro q
  induction q with
  | zero =>
    intro V _ _ _ G M a b
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact b _ (mem_ball_self (by positivity))
  | succ q ih =>
    intro V _ _ _ G M a b
    let s := (q+1:ℝ)*r
    have sub (z : Fin p → ℂ) (hz : z ∈ ball 0 s) :
        ball z r ⊆ ball 0 ((((q+1:ℕ):ℝ)+1)*r) := by
      intro y hy
      rw [mem_ball] at hz hy ⊢
      refine lt_of_le_of_lt (dist_triangle y z 0) ?_
      unfold s at hz
      push_cast; linarith
    have inside (z : Fin p → ℂ) (hz : z ∈ ball 0 s) := sub z hz (mem_ball_self hr)
    have h (z : Fin p → ℂ) (hz : z ∈ ball 0 s) : ‖fderiv ℂ G z‖ ≤ (2*M)/r := by
      apply Complex.norm_fderiv_le_div_of_mapsTo_ball _ _ hr
      · exact fun y hy => (a y (sub z hz hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [mem_closedBall,dist_eq_norm]
        exact (norm_sub_le _ _).trans ((add_le_add (b _ (sub z hz hy)) (b _ (inside z hz))).trans_eq
          (two_mul _).symm)
    rw [← norm_iteratedFDeriv_fderiv]
    refine (ih (fun z hz => a.fderiv z (inside z hz)) h).trans_eq ?_
    rw [pow_succ]; ring

lemma right {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} (hf : ContDiffAt ℝ p f 0) (L : U →L[ℝ] V) (v : Fin p → U) :
    iteratedFDeriv ℝ p (f ∘ L) 0 v = iteratedFDeriv ℝ p f 0 (fun i => L (v i)) := by
  obtain ⟨s,hs,g⟩ := hf.contDiffOn (le_refl _) (by simp)
  obtain ⟨t,sub,op,ht⟩ := _root_.mem_nhds_iff.mp hs
  have up := op.preimage L.continuous
  have o : L 0 ∈ t := by rw [map_zero]; exact ht
  have b := L.iteratedFDerivWithin_comp_right (g.mono sub) op.uniqueDiffOn up.uniqueDiffOn o
    (i := p) le_rfl
  rw [iteratedFDerivWithin_of_isOpen p up o,iteratedFDerivWithin_of_isOpen p op o,map_zero] at b
  rw [b]; rfl

def pulse (i : Fin p) : Fin p → ℝ := Pi.single i 1

def realAxes (p : ℕ) : (Fin p → ℝ) →L[ℝ] (Fin p → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
lemma realPulse (i : Fin p) : ‖realAxes p (pulse i)‖ = 1 := by
  have e : realAxes p (pulse i) = (Pi.single i 1 : Fin p → ℂ) := by
    funext j
    change (((Pi.single i 1 : Fin p → ℝ) j) : ℂ) = _
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  rw [e,Pi.norm_single,norm_one]

def Extension (ρ M : ℝ) (f : (Fin p → ℝ) → ℝ) : Prop :=
  ∃ H : (Fin p → ℂ) → ℂ, AnalyticOnNhd ℂ H (ball 0 ρ) ∧
    (∀ z ∈ ball 0 ρ, ‖H z‖ ≤ M) ∧ (Complex.ofRealCLM ∘ f) =ᶠ[𝓝 0] H ∘ realAxes p

lemma extract {f : (Fin p → ℝ) → ℝ} (hf : ContDiffAt ℝ p f 0)
    (hr : 0 < r) (h : Extension ((p+1:ℝ)*r) B f) :
    |iteratedFDeriv ℝ p f 0 pulse| ≤ B * (2/r)^p := by
  obtain ⟨H,a,b,g⟩ := h
  have ha : ContDiffAt ℂ p H 0 := (a 0 (mem_ball_self (by positivity))).contDiffAt
  have eq := (g.iteratedFDeriv ℝ p).self_of_nhds
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf le_rfl] at eq
  have v : (↑(iteratedFDeriv ℝ p f 0 pulse):ℂ) =
      iteratedFDeriv ℂ p H 0 (fun i => realAxes p (pulse i)) := by
    have b' := right (ha.restrict_scalars ℝ) (realAxes p) pulse
    rw [← ha.restrictScalars_iteratedFDeriv (𝕜 := ℝ),← eq] at b'
    exact b'
  rw [← Real.norm_eq_abs, ← Complex.norm_real, v]
  refine le_trans ((iteratedFDeriv ℂ p H 0).le_opNorm _) ?_
  simp only [realPulse,prod_const_one,mul_one]
  exact cauchy _ hr a b

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
