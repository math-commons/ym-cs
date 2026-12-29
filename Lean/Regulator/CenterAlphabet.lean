import LocalRemainder

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A)

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution
variable (j : Free l M) (k : Axis)

abbrev OutputSeries (M : Shape) := YMCS.AbsoluteSeries.A (AngleSlot M →₀ ℕ)

def assemble (M : Shape) : (AngleSlot M → ℝ) →L[ℝ] Space M :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v e c => v (e,c)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def componentCL (j : Free l M) (k : Axis) : Space2 l M →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℝ) k).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) j))

def rawComponent (u : AngleSlot M → ℝ) := (componentCL j k) (selected B (assemble M u))

lemma raw_vanish : rawComponent B j k 0 = 0 := by
  rw [rawComponent,map_zero,selected_zero,map_zero]

variable (a : ContDiffAt ℝ ω (selected B) 0)
include a

lemma raw_smooth : ContDiffAt ℝ ω (rawComponent B j k) 0 := by
  apply (componentCL j k).contDiff.contDiffAt.comp
  have e : ContDiffAt ℝ ω (selected B) (assemble M 0) := by rwa [map_zero]
  exact e.comp _ (assemble M).contDiff.contDiffAt

lemma raw_derivative (v : AngleSlot M → ℝ) :
    fderiv ℝ (rawComponent B j k) 0 v = componentCL j k (response B (assemble M v)) := by
  have p : HasFDerivAt (selected B) (response B) (assemble M 0) := by
    rw [map_zero]
    exact (a.differentiableAt (by simp)).hasFDerivAt
  have q := p.comp (0:AngleSlot M → ℝ) (assemble M).hasFDerivAt
  have e := (componentCL j k).hasFDerivAt.comp (0:AngleSlot M → ℝ) q
  exact DFunLike.congr_fun e.fderiv v

omit a in
lemma assemble_sum (v : AngleSlot M → ℝ) :
    assemble M v = ∑ x, ∑ i, ∑ c, v ((x,i),c) • probe x i c := by
  ext ⟨x,i⟩ k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,probe,mul_ite,mul_one,mul_zero,ite_and]
  simp [assemble]


end
end YMCS.Torus.Vacuum.Slice
