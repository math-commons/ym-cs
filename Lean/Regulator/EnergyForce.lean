import JointFrame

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

open YMCS.SeriesGradient
variable {I : Type} [Fintype I] (L : I → Series (Letter l M)) {ρ : ℝ}
  (u : Letter l M → ℝ) (hu : ∀ j, |u j| ≤ 1)


variable (a : Models L ρ β τ A) (p : 0 < ρ)

def forcing (ρ : ℝ) (i : Slot l M) := (-(ρ/4)⁻¹ * ρ⁻¹) • SeriesGradient.marked L (.inl i)

include a p
lemma free_slope (i : Slot l M) :
    ρ⁻¹ • evaluate (unitPoint u hu) (SeriesGradient.marked L (.inl i)) =
    componentCL i.1 i.2 (grad l M β τ A (aim ρ u)) := by
  let z := aim ρ u
  let f := fun x => energy l M β τ A (z.1,x)
  let D := fderiv ℝ (total L) ((1/4:ℝ) • u)
  have d : HasFDerivAt (total L) D (plane ρ u z.2) := by
    rw [show z = aim ρ u from rfl,origin]
    exact (total_read u L hu).differentiableAt.hasFDerivAt
  have e : HasFDerivAt (fun x => Complex.ofReal (f x)) (D.comp (ρ⁻¹ • insertCL l M)) z.2 :=
    (d.comp _ (plane_deriv u ρ)).congr_of_eventuallyEq (on_plane L u hu a p).symm
  have df : DifferentiableAt ℝ f z.2 :=
    (Complex.reCLM.hasFDerivAt.comp _ e).differentiableAt
  have g := DFunLike.congr_fun (e.unique (Complex.ofRealCLM.hasFDerivAt.comp _
    df.hasFDerivAt)) (pulse i.1 i.2)
  rw [ContinuousLinearMap.comp_apply,_root_.smul_apply,insert_pulse,map_smul] at g
  rw [marked_read _ _ _ hu]
  change _ = Complex.ofReal (grad l M β τ A (aim ρ u) i.1 i.2)
  rw [← gradient_test]
  exact g

theorem represent_force : Represents β τ A (ρ/4) (forcing L ρ) := by
  intro i v hv
  rw [forcing,map_smul,mul_smul,free_slope L v hv a p,force,map_smul (jointCL l M)]
  rfl


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
