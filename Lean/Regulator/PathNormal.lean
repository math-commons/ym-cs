import PathFree
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}

variable (f : Free d θ F) (hd : 0 ≤ d) (a : 0 < θ) (b : θ ≤ 1)

include f hd in
lemma squared_range :
    FiniteRange (1 - (normed F)ᴴ * normed F) (d+d) := by
  intro x y p
  have e : x ≠ y := by
    rintro rfl
    rw [dist_self] at p
    linarith
  rw [Matrix.sub_apply,range_mul (range_star (normed_range f)) (normed_range f) x y p,
    one_apply_ne e,sub_zero]

include f hd a b in
lemma square_row (x : State (fine l M)) :
    ∑ y, Real.exp (1 * dist (site x) (site y)) *
      ‖(1 - (normed F)ᴴ * normed F) x y‖ ≤ shell d := by
  refine WilsonFree.row (squared_range f hd) ?_ (by norm_num : (0:ℝ) ≤ 1) x
  refine (SpectralGap.dirac _ a.le b (normed_bound f) (normed_lower f)).trans ?_
  exact sub_le_self _ (by positivity)

include h f hd in
lemma star_row (sm : r ≤ 1) (x : State (fine l M)) :
    ∑ y, Real.exp (r * dist (site x) (site y)) * ‖(normed F)ᴴ x y‖ ≤ shell d := by
  refine (WilsonFree.row (range_star (normed_range f))
    (by rw [← star_eq_conjTranspose,norm_star]; exact normed_bound f) h.le x).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (WilsonFree.price_pos (by norm_num : (0:ℝ) < 1)).le
  nlinarith

lemma normed_embed (F : Kernel (fine l M)) :
    embed (AngleSlot M →₀ ℕ) (normed F) = (1/5 : ℝ) • embed _ F := by
  ext i j
  simp only [embed,Matrix.map_apply,normed,Matrix.smul_apply,← Complex.coe_smul (1/5 : ℝ),
    Algebra.algebraMap_eq_smul_one,smul_eq_mul,mul_smul]
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
