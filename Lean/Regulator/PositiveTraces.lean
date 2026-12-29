import ActualDefect
import WilsonNormal
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Laws
variable {N : Shape} {W : Laws N}

def zE (W : Laws N) := ∫ U, W.e U ∂prior N
def zP (W : Laws N) := ∫ U, W.p U ∂prior N
def positive (W : Laws N) := 0 < W.zE ∧ 0 < W.zP

theorem nonzero (M : Shape) (β : ℝ) (k : ℤ) : (start M β k).live 1 := by
  apply alive (initial _ _ _)
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (gauge_pos _ _).ne') (pow_ne_zero _ ?_)
  split
  · exact star_ne_zero.mpr (WilsonFree.det_ne M)
  · exact WilsonFree.det_ne M

lemma prior_open (M : Shape) : (prior M).IsOpenPosMeasure := by
  unfold prior
  infer_instance

theorem actual_positive (M : Shape) (β : ℝ) (k : ℤ) : (start M β k).positive := by
  letI := prior_open M
  have h := nonzero M β k
  exact ⟨integral_pos_of_integrable_nonneg_nonzero (x := 1) (gauge_continuous β)
      (gauge_integrable β) (fun _ => (gauge_pos _ _).le) h.2.1.ne',
    integral_pos_of_integrable_nonneg_nonzero (x := 1)
      ((gauge_continuous β).mul ((determinant_continuous k).norm.pow 2))
      (paired_integrable β k) (paired_nonneg β k) h.2.2.ne'⟩

def reference (W : Laws N) := Real.sqrt (W.zE * W.zP)

def scale (W : Laws N) (Y : Laws M) := Real.exp (Y.loss 1) * W.reference

theorem reference_pos (h : W.positive) : 0 < W.reference :=
  Real.sqrt_pos.mpr (mul_pos h.1 h.2)

theorem scale_pos (h : W.positive) (Y : Laws M) : 0 < W.scale Y :=
  mul_pos (Real.exp_pos _) (reference_pos h)

lemma scale_log (h : W.positive) (Y : Laws M) :
    Real.log (W.scale Y) = Y.loss 1 + Real.log W.reference := by
  rw [scale,Real.log_mul (Real.exp_pos _).ne' (reference_pos h).ne',Real.log_exp]

theorem initial_scale (β : ℝ) (k : ℤ) :
    (start M β k).scale (start M β k) = (start M β k).reference := by
  rw [scale,zero_loss _ _ (nonzero M β k),Real.exp_zero,one_mul]

end Laws

end
end YMCS.Torus.Vacuum.Comparison
