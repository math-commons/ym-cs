import CloverShellStationEvaluate
/-! Explicit two-sided estimates convert the actual projective coordinates to operator distances on links. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}

lemma chart_input (a : Small 1 V) (e : Site M × Axis) (j : Axis) :
    |Vacuum.coord V e j| ≤ 2 * op.d (V e) 1 := by
  have h : op.d (V e) 1 ^ 2 = 2*defect (V e) := wilson_norm _
  have x : 0 ≤ op.d (V e) 1 := norm_nonneg _
  have w : defect (V e) ≤ 1/2 := by nlinarith only [a e,h,x]
  have y := Slice.Continuation.Combined.get_bound (V e) j w
  rw [← h,sqrt_sq x] at y
  exact y

lemma curve_square (v : Axis → ℝ) :
    Prediction.size (line v 1)^2 = 1+(v 0)^2+(v 1)^2+(v 2)^2 := by
  unfold Prediction.size
  rw [quaternion_det (quaternion_line _ _),Complex.ofReal_re]
  simp [line,algebra,Complex.normSq_apply,one_apply]
  rw [sq_sqrt (by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)])]
  ring

lemma chart_output {v : Axis → ℝ} (a : 0 ≤ d) (h : ∀ i, |v i| ≤ d) :
    op.d (curve v 1) 1 ≤ 3*d := by
  have y : op.d (curve v 1) 1 ^ 2 = 2*defect (curve v 1) := wilson_norm _
  have f : ((curve v 1).val 0 0).re = (Prediction.size (line v 1))⁻¹ := by
    rw [YMCS.Ward.Link.normalized]
    simp only [Matrix.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,YMCS.Ward.Link.header,mul_one]
    rfl
  rw [defect,trace_fin_two,(quaternion (curve v 1)).1,Complex.add_re,Complex.conj_re,f] at y
  have u := size_line v
  have k := zero_lt_one.trans_le u
  have e : 2 - Prediction.size (line v 1) ≤ (Prediction.size (line v 1))⁻¹ := by
    rw [← one_div,le_div_iff₀ k]
    nlinarith only [sq_nonneg (Prediction.size (line v 1)-1)]
  have p (i) : (v i)^2 ≤ d^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 3*d)
  nlinarith only [p 0,p 1,p 2,curve_square v,u,y,e]

end
end YMCS.Torus.Vacuum.Forest
