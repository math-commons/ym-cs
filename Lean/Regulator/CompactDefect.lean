import AnglePrediction

open Finset Filter
namespace YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Torus YMCS.Torus.Vacuum
open scoped Classical
noncomputable section
variable {J : Type*} [AddCommMonoid J] {M : Shape} {l : ℕ+}

open Matrix

/-- A holomorphic extension on arbitrary coefficient matrices. At
actual compact inputs this equals the Wilson defect, and the
estimate is quadratic without cancellation between distant anchors. -/
def quadratic (B : Two (A J)) := (1/2:ℝ) • (B-1).det

lemma read_quadratic (v : Value J) {B : Two (A J)} {g : SU} (e : read v B = g.val) :
    evaluate v (quadratic B) = (defect g : ℂ) := by
  have h : read v (B-1) = g.val - 1 := by
    rw [← e]
    ext i j
    simp [read,Matrix.one_apply]
  have r := (mem_specialUnitaryGroup_iff.mp g.property).2
  rw [det_fin_two] at r
  rw [quadratic,map_smul,read_det,h,det_fin_two,Complex.real_smul,defect,
    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_div,Complex.conj_eq_iff_re.mp (real_trace g),
    trace_fin_two]
  simp only [Matrix.sub_apply,one_apply_eq,one_apply_ne (show (0:Color) ≠ 1 by decide),
    one_apply_ne (show (1:Color) ≠ 0 by decide),sub_zero,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  linear_combination r / 2

lemma quadratic_bound {B : Two (A J)} {a : ℝ} (h : Near B a) :
    ‖quadratic B‖ ≤ a^2 := by
  have na := (norm_nonneg _).trans (h 0 0)
  have b (i j k m) : ‖(B-1) i j * (B-1) k m‖ ≤ a^2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h _ _) (norm_nonneg _) na)
  rw [quadratic,det_fin_two,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (b _ _ _ _) (b _ _ _ _))) (by norm_num : 0 ≤ (1/2:ℝ))).trans ?_
  linarith

lemma adj_read (v : Value J) {B : Two (A J)} {g : SU} (e : read v B = g.val) :
    read v B.adjugate = (g⁻¹).val := by
  rw [inv_adjugate,← e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [read,adjugate_fin_two]

lemma adj_bound {B : Two (A J)} {a : ℝ} (h : Near B a) :
    Near B.adjugate a := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  · simpa using h 1 1
  · simpa using h 0 1
  · simpa using h 1 0
  · simpa using h 0 0

def comparison (V B : Two (A J)) := quadratic (V * B.adjugate)

lemma comp_read (v : Value J) {B V : Two (A J)} {g u : SU}
    (b : read v B = g.val) (p : read v V = u.val) :
    evaluate v (comparison V B) = (defect (u*g⁻¹) : ℂ) := by
  refine read_quadratic v ?_
  rw [read_mul,p,adj_read v b]
  rfl

lemma comp_bound {B V : Two (A J)} {a b : ℝ} (hv : Near V a) (hp : Near B b) :
    ‖comparison V B‖ ≤ (a+b+2*a*b)^2 := quadratic_bound (hv.mul (adj_bound hp))

end
end YMCS.MeanSeries
