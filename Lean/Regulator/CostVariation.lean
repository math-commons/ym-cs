import LinkCost
import ProbeCauchy
import PhysicalVariation
/-! Decompose the joint energy. The dummy colour in oneLink is fixed. -/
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

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation

def fineInput (l : ℕ+) (M : Shape) : JointPoint l M →L[ℝ] Vars (fine l M) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z i => fill z.2 i.1 i.2
    map_add' := fun z w => by
      funext i
      simp only [Prod.snd_add,Pi.add_apply,fill]
      split <;> simp
    map_smul' := fun r z => by
      funext i
      change fill (r • z.2) i.1 i.2 = _
      rw [fill_scale]
      rfl }

lemma tangent_fine (u : AngleSlot M) :
    fineInput l M (tangent B (unit u)) = fun i => unrotated B i u := rfl

def cost (l : ℕ+) (e : Site M × Axis) := oneLink l (e,0)

lemma cost_reg (e : Site M × Axis) : ContDiffAt ℝ ω (cost l e) 0 := by
  obtain ⟨b,_,_,_,a⟩ := local_data l zero_lt_one
  obtain ⟨T,g,_⟩ := a M (e,0)
  have c := (analytic_eval T (show ‖rescaleChart l M b 0‖ < 1 from by simp)).comp
    0 (rescaleChart l M b).contDiff.contDiffAt
  apply (Complex.reCLM.contDiff.contDiffAt.comp 0 c).congr_of_eventuallyEq
  filter_upwards [g] with z h
  exact (congrArg Complex.re h).symm

include old in
lemma energy_split :
    energy l M β τ A = (l.val:ℝ) • (value β A ∘ fineInput l M) +
      τ⁻¹ • (fun z => ∑ e, cost l e z) := by
  have hb := (Schur.history (tower_properties (data old).2.1).1).1
  funext z
  simp only [energy,testCost,charge,distance,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,value,rawPoint,cost,oneLink,Fintype.sum_prod_type]
  rw [sum_comm]
  change (l.val:ℝ)/β * (A _ + β/l.val/τ * _) = (l.val:ℝ) * (A (lift (fill z.2))/β) + _
  simp only [div_eq_mul_inv]
  have hl : (l.val:ℝ) ≠ 0 := by positivity
  field_simp

include old in
theorem energy_derivative (v : Fin p → JointPoint l M) :
    iteratedFDeriv ℝ p (energy l M β τ A) 0 v =
    (l.val:ℝ) * iteratedFDeriv ℝ p (value β A) 0 (fun i => fineInput l M (v i)) +
      τ⁻¹ * ∑ e, iteratedFDeriv ℝ p (cost l e) 0 v := by
  have a := (analytic old).of_le (show (p : WithTop ℕ∞) ≤ ω by simp)
  have b := a
  rw [← (fineInput l M).map_zero] at b
  have c := b.comp 0 (fineInput l M).contDiff.contDiffAt
  have d : ∀ e : Site M × Axis, e ∈ univ → ContDiffAt ℝ p (cost l e) 0 :=
    fun e _ => (cost_reg e).of_le (by simp)
  have g : ContDiffAt ℝ p (fun z => ∑ e : Site M × Axis, cost l e z) 0 :=
    ContDiffAt.sum d
  have c' : ContDiffAt ℝ p ((l.val:ℝ) • (value β A ∘ fineInput l M)) 0 := c.const_smul (l.val:ℝ)
  have g' : ContDiffAt ℝ p (τ⁻¹ • (fun z => ∑ e : Site M × Axis, cost l e z)) 0 :=
    g.const_smul τ⁻¹
  rw [energy_split old,iteratedFDeriv_add_apply c' g',
    iteratedFDeriv_const_smul_apply c,iteratedFDeriv_const_smul_apply g,
    iteratedFDeriv_fun_sum_apply d,_root_.add_apply,
    _root_.smul_apply,_root_.smul_apply,
    _root_.sum_apply,Mixed.right a]
  rfl

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
