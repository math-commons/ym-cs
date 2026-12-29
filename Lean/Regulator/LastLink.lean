import PhysicalSchur
import DoubleTest
import RawClassical
/-! Keep the old action in the Hessian. Its derivative in an output
direction drops out identically, before passing to any estimate. -/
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
abbrev JointPoint (l : ℕ+) (M : Shape) := Space M × Space2 l M

def code (l : ℕ+) (M : Shape) : JointPoint l M →L[ℝ] (Letter l M → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => Sum.elim (fun i => z.2 i.1 i.2) (fun e => z.1 e.1 e.2)
    map_add' := fun _ _ => by ext (i|i) <;> rfl
    map_smul' := fun _ _ => by ext (i|i) <;> rfl }

def rescaleChart (l : ℕ+) (M : Shape) (b : ℝ) := b⁻¹ • code l M

def oneLink (l : ℕ+) (e : AngleSlot M) (z : JointPoint l M) :=
  defect (lag l M (rawPoint z.2) (lift z.1) e.1)

lemma high_code (i : Slot l M) : code l M (0,Slice.pulse i.1 i.2) =
    Pi.single (.inl i) 1 := insert_pulse i

lemma low_code (e : AngleSlot M) : code l M (direction e,0) = Pi.single (.inr e) 1 := by
  funext j
  cases j with
  | inl k => change (0:ℝ) = _; simp
  | inr k =>
    change unit e k = _
    simp [unit,Pi.single_apply]

lemma change_link (hb : 0 < β) (e : AngleSlot M) (z : JointPoint l M) (t : ℝ) :
    energy l M β τ A (z + t • (direction e,0)) - energy l M β τ A z =
      τ⁻¹ * (oneLink l e (z + t • (direction e,0)) - oneLink l e z) := by
  let u := unpack z.1
  have eq : (z + t • (direction e,0)).2 = z.2 := by simp
  have p : lift (z + t • (direction e,0)).1 = perturb u e t := by
    rw [perturb,map_add,map_smul]
    rfl
  have q : lift z.1 = perturb u e 0 := by simp [perturb,u,assemble_unpack]
  have b : (l.val:ℝ) ≠ 0 := by positivity
  have h := increment u e (rawPoint z.2) t
  unfold penaltyLink at h
  simp only [energy,testCost,charge,oneLink,eq,p,q,lag]
  rw [← h]
  field_simp
  ring

variable {b : ℝ}

lemma series_read (a : 0 < b) (e : AngleSlot M) {T : Series (Letter l M)}
    (read : ∀ (v : Letter l M → ℝ) hv, evaluate (unitPoint v hv) T =
      ↑(oneLink l e (b • jointCL l M v))) :
    (evaluateReal T ∘ rescaleChart l M b) =ᶠ[𝓝 0] fun z => (oneLink l e z : ℂ) := by
  have p : ‖rescaleChart l M b 0‖ < 1 := by simp
  filter_upwards [((rescaleChart l M b).continuous.continuousAt.norm.eventually (gt_mem_nhds p))] with z hz
  rw [Function.comp_apply,eval_eq _ _ (lift_point hz),read]
  have r : b • jointCL l M (rescaleChart l M b z) = z := by
    change b • jointCL l M (b⁻¹ • code l M z) = _
    rw [map_smul,smul_inv_smul₀ a.ne']
    rfl
  rw [r]

lemma control (b : ℝ) : ∀ᶠ z in 𝓝 0, ‖rescaleChart l M b z‖ < 1/16 := by
  refine (rescaleChart l M b).continuous.continuousAt.norm.eventually (gt_mem_nhds ?_)
  simp

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
