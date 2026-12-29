import QuadraticDet
import MassTuning
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.Vertices
open YMCS.Ward
variable {τ : ℝ} (W : Form (Slice.bare l M τ energy 1 1))

variable {z m H β : ℝ} (s : Scale l m H) {k : ℤ}
    {D : Site (fine l M) → HighSeries l M}

variable {G R : ℂ} {X : Modes l M} {t : ℝ}

theorem pure_real (h : Complex.exp G = varying W (density β 0) t X) :
    Complex.exp (G.re:ℂ) = varying W (density β 0) t X := by
  rw [← Complex.ofReal_exp,← Complex.norm_exp,h]
  simp only [varying,empty_eq,← Complex.ofReal_div,← Complex.ofReal_mul,Complex.norm_real]
  rw [Real.norm_of_nonneg]
  have e : 0 ≤ haarSin (offset W t X) := prod_nonneg (fun _ _ => sq_nonneg _)
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (div_nonneg (gauge_pos _ _).le (gauge_pos _ _).le)
    (Real.exp_pos _).le) e) (Real.exp_pos _).le

theorem signed_real (h : Complex.exp G = varying W (density β 0) t X)
    (d : Complex.exp (G + R) = varying W (density β k) t X) :
    Complex.exp (G.re + R) = varying W (density β k) t X := by
  rw [Complex.exp_add] at d ⊢
  rw [pure_real W h,← h,d]

theorem pair_real (h : Complex.exp G = varying W (density β 0) t X)
    (d : Complex.exp (G + R) = varying W (density β k) t X) :
    Complex.exp ((G.re:ℂ) + ((2*R.re:ℝ):ℂ)) =
      varying W (fun Z => (paired β k Z:ℂ)) t X := by
  have c : varying W (density β (-k)) t X = conj (varying W (density β k) t X) := by
    simp only [varying,density,conjugate_det,map_mul,map_div₀,Complex.conj_ofReal]
  have u := positive_ratio W β k t X
  rw [c,← d,← h,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.norm_exp,Complex.add_re] at u
  apply mul_right_cancel₀ (Complex.exp_ne_zero G)
  have a : Complex.exp G = Complex.exp (G.re:ℂ) := h.trans (pure_real W h).symm
  rw [← u,a,← Complex.exp_add,← Real.exp_nat_mul,
    Complex.ofReal_exp]
  congr 1
  push_cast
  ring

end
end YMCS.Torus.Vacuum.Comparison
