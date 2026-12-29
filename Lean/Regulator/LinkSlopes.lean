import LastLink
/-! Differentiate the identity on one output bond in the physical
coordinates. The second slot may be coarse or fine. -/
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
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation

variable {b : ℝ} {T : Series (Letter l M)}

def Reads (b : ℝ) (e : AngleSlot M) (T : Series (Letter l M)) : Prop :=
  evaluateReal T ∘ rescaleChart l M b =ᶠ[𝓝 0] fun z => (oneLink l e z : ℂ)

variable (old : Solved τ (fine l M) β D A)
include old

lemma direct_probe (e : AngleSlot M) (a : Reads b e T) :
    Complex.ofRealCLM ∘ Reduced.probe (energy l M β τ A) (direction e) =ᶠ[𝓝 0]
      fun z => ((τ⁻¹ * b⁻¹ : ℝ) : ℂ) * evaluateReal (partialRow T (.inr e))
        ((4:ℝ) • rescaleChart l M b z) := by
  have hb := (Schur.history (tower_properties (data old).2.1).1).1
  filter_upwards [(regular_energy old).eventually (by simp),control b,
    EventuallyEq.eventuallyEq_nhds a] with z d h eq
  let v : JointPoint l M := (direction e,0)
  let L := rescaleChart l M b
  let w (t : ℝ) := z + t • v
  have dw : HasDerivAt w v 0 := (ray_linear _).const_add _
  have zero : w 0 = z := by simp [w]
  have s : ‖L z‖ < 1/4 := h.trans (by norm_num : (1:ℝ)/16 < 1/4)
  have r := ((analytic_eval T (s.trans (by norm_num : (1:ℝ)/4 < 1))).differentiableAt (by simp)).hasFDerivAt
  have g := (r.comp z L.hasFDerivAt)
  have q := Complex.ofRealCLM.hasFDerivAt.comp z (d.differentiableAt (by simp)).hasFDerivAt
  rw [← zero] at g q
  have t := ((g.comp_hasDerivAt 0 dw).sub_const (evaluateReal T (L z))).const_mul (↑(τ⁻¹) : ℂ)
  have f := (q.comp_hasDerivAt 0 dw).sub_const (↑(energy l M β τ A z) : ℂ)
  have tend := dw.continuousAt.tendsto
  rw [zero] at tend
  have id := f.unique (t.congr_of_eventuallyEq (by
    filter_upwards [tend.eventually eq] with u hu
    simp only [Function.comp_apply,Complex.ofRealCLM_apply] at hu ⊢
    rw [show evaluateReal T (L (w u)) = _ from hu,
      show evaluateReal T (L z) = _ from eq.eq_of_nhds,
      ← Complex.ofReal_sub,← Complex.ofReal_sub,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (change_link hb e z u)))
  rw [zero] at id
  refine id.trans ?_
  have l₁ : L v = b⁻¹ • Pi.single (.inr e) 1 := by
    change b⁻¹ • code l M (direction e,0) = _
    rw [low_code]
  rw [ContinuousLinearMap.comp_apply,l₁,map_smul,read_partial T s,Complex.real_smul,
    Complex.ofReal_mul,mul_assoc]

def twiceAt (τ b : ℝ) (T : Series (Letter l M)) (e : AngleSlot M) (j : Letter l M)
    (z : JointPoint l M) :=
  ((τ⁻¹ * b⁻¹ * (4 * b⁻¹) : ℝ) : ℂ) *
    evaluateReal (partialRow (partialRow T (.inr e)) j) ((16:ℝ) • rescaleChart l M b z)

theorem direct_slope (e : AngleSlot M) (a : Reads b e T)
    (v : JointPoint l M) (j : Letter l M) (hv : code l M v = Pi.single j 1) :
    (fun z => ↑(fderiv ℝ (Reduced.probe (energy l M β τ A) (direction e)) z v)) =ᶠ[𝓝 0]
      twiceAt τ b T e j := by
  filter_upwards [(regular_energy old).eventually (by simp),control b,
    (direct_probe old e a).eventuallyEq_nhds] with z d h eq
  let g := Reduced.probe (energy l M β τ A) (direction e)
  have dg : DifferentiableAt ℝ g z := (ContinuousLinearMap.apply ℝ ℝ
    (direction e,(0:Space2 l M))).differentiableAt.comp _ d.analyticAt.fderiv.differentiableAt
  have first := Complex.ofRealCLM.hasFDerivAt.comp z dg.hasFDerivAt
  let L := (4:ℝ) • rescaleChart l M b
  have m : ‖L z‖ < 1/4 := by
    change ‖(4:ℝ) • rescaleChart l M b z‖ < _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (4:ℝ) > 0)]
    linarith
  have test := ((analytic_eval (partialRow T (.inr e)) (m.trans (by norm_num : (1:ℝ)/4 < 1))).differentiableAt
    (by simp)).hasFDerivAt.comp z L.hasFDerivAt
  have q := test.const_mul ((τ⁻¹ * b⁻¹ : ℝ) : ℂ)
  have id := DFunLike.congr_fun (first.unique (q.congr_of_eventuallyEq eq)) v
  refine id.trans ?_
  have lv : L v = (4*b⁻¹) • Pi.single j 1 := by
    change (4:ℝ) • b⁻¹ • code l M v = _
    rw [hv,smul_smul]
  rw [_root_.smul_apply,ContinuousLinearMap.comp_apply,lv,map_smul,read_partial _ m,Complex.real_smul]
  have f : (4:ℝ) • L z = (16:ℝ) • rescaleChart l M b z := by
    change (4:ℝ) • (4:ℝ) • rescaleChart l M b z = _
    rw [smul_smul]; norm_num
  simp only [f,twiceAt,Complex.ofReal_mul,smul_eq_mul,mul_assoc]

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
