import SlotPacking
import ProfileBasis
/-! Point bases for true link coordinates and the joint stationary chart. -/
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
open Real
variable {I J : Type} (l : ℕ+) (m : I → Shape)

def atomAt (l : ℕ+) (M : Shape) (y : Letter l M) :=
  jointCL l M (Pi.single y 1)

lemma atom_code (M : Shape) (y : Letter l M) :
    code l M (atomAt l M y) = Pi.single y 1 := by
  funext j
  cases j <;> rfl

lemma joint_basis (z : JointPoint l M) : (∑ y, code l M z y • atomAt l M y) = z := by
  simp only [atomAt,← map_smul,← map_sum]
  have h : (∑ y, code l M z y • (Pi.single y (1:ℝ) : Letter l M → ℝ)) = code l M z := by
    funext i
    cases i <;> simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [h]
  rfl

theorem joint_frame :
    YMCS.Variation.Frame (fun i => marks l (m i)) (fun i => ⇑(code l (m i)))
      (fun i => atomAt l (m i)) :=
  ⟨pack_joint l m,fun _ => joint_basis l⟩

theorem fine_frame :
    YMCS.Variation.Frame (fun i => siteOf l (m i))
      (fun i (x : Vars (fine l (m i))) => x) (fun _ => unit) :=
  ⟨pack_fine l m,fun _ => split_inputs⟩

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
