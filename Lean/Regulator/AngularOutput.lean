import RadialInverse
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

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

open Colour YMCS.Ward.Link
open scoped Matrix.Norms.Operator

variable (p : 0 < t)
  (rr : ∀ z : Angular.R, Box z → Angular.undo (t • z) = rad (length (t • z)) • (t • z))
  (v : AngleSlot M → ℝ)

include p
lemma size_at (e : Site M × Axis) :
    length (t • assemble M v e) = radius t v e := by
  change ‖t • WithLp.toLp 2 (assemble M v e)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos p,radius]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (assemble M v e))),
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem chart_at : YMCS.Ward.Link.chart (t/2) (Vacuum.lift (atField t v)) = (2:ℝ) • v := by
  funext i
  rw [YMCS.Ward.Link.chart,Vacuum.lift,YMCS.Ward.Link.extract,one_mul,atField,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul]
  change t * v i / (t/2) = _
  field_simp

theorem out_angle (i : AngleSlot M) :
    YMCS.Ward.Link.angular (t/2) (Vacuum.lift (atField t v)) i = 2 * (YMCS.Ward.Link.angles t v i) := by
  have d : (2:ℝ) • assemble M v i.1 = assemble M ((2:ℝ) • v) i.1 := by
    rw [map_smul]; rfl
  have e : radius (t/2) ((2:ℝ) • v) i.1 = radius t v i.1 := by
    rw [← size_at (half_pos p),← size_at p,← d,smul_smul,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [YMCS.Ward.Link.angular,chart_at p v,YMCS.Ward.Link.angles,YMCS.Ward.Link.angles,e,Pi.smul_apply,smul_eq_mul]
  ring

include rr in
theorem radial_read (b : Box v) (i : AngleSlot M) :
    YMCS.Ward.Link.angular (t/2) (Vacuum.lift (atField t v)) i =
      2 * (v i + physical Angular.undo t v i) := by
  have g : Box (assemble M v i.1) := fun j => b (i.1,j)
  rw [out_angle p,YMCS.Ward.Link.angles,physical,rr _ g,size_at p,Pi.smul_apply,smul_eq_mul,
    Pi.smul_apply,smul_eq_mul]
  change _ = 2 * (v i + t⁻¹ * (rad (radius t v i.1) * (t*v i) - t*v i))
  field_simp
  ring

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
