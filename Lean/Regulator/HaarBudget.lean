import MeasuredScalar
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Real

structure Budget where
  a : ℝ
  v : ℝ
  C : ℝ
  R : ℝ
  L : ℝ
  K : ℝ
  d : ℝ
  η : ℝ
  growth : 1 ≤ a
  cost : 0 ≤ C
  residual : 0 ≤ R
  tilt : 0 ≤ L
  vol : 0 ≤ v
  tail : 0 ≤ d
  gap : 0 < η
  margin : (C/a + L)*v + η ≤ d/2

namespace Budget

def charge (p : Budget) (B : ℝ) := p.C*p.v*B + p.R/B
def fee (p : Budget) (B : ℝ) := p.C/p.a*p.v*B - 2*p.R/B
def cap (p : Budget) (B : ℝ) := p.K - p.η*B - p.fee B
def large (p : Budget) (B : ℝ) := 0 < B ∧ log 2 ≤ p.η*B

variable (p : Budget) {F B : ℝ}

lemma ap : 0 < p.a := zero_lt_one.trans_le p.growth


lemma tail_le (h : 0 ≤ B) :
    p.K + p.L*p.v*B - p.d*B/2 ≤ p.cap B := by
  unfold cap fee
  linarith only [mul_le_mul_of_nonneg_right p.margin h,div_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.residual) h]

lemma fee_le (h : 0 < B) (g : (1+p.a)*B ≤ F) : p.charge B ≤ p.fee F - p.fee B := by
  have e : p.C*p.v*B = p.C/p.a*p.v*(p.a*B) := by field_simp [p.ap.ne']
  have b : 2*B ≤ F := by linarith only [g,le_mul_of_one_le_left h.le p.growth]
  have f : 0 < F := lt_of_lt_of_le (by positivity) b
  have r : 2*p.R/F ≤ p.R/B := by
    rw [div_le_div_iff₀ f h]
    linarith only [mul_le_mul_of_nonneg_left b p.residual]
  have d := mul_le_mul_of_nonneg_left (show p.a*B ≤ F-B by linarith only [g])
    (mul_nonneg (div_nonneg p.cost p.ap.le) p.vol)
  unfold charge fee
  rw [e,mul_div_assoc 2 p.R B]
  linarith only [d,r]

lemma decay (h : p.large B) (g : (1+p.a)*B ≤ F) :
    log 2 + p.charge B + p.cap F ≤ p.cap B := by
  have k : B ≤ p.a*B := le_mul_of_one_le_left h.1.le p.growth
  have e := mul_le_mul_of_nonneg_left (show B ≤ F - B by linarith only [g,k]) p.gap.le
  unfold cap
  linarith only [h.2,e,p.fee_le h.1 g]

lemma advance {x y u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (h : p.large B) (g : (1+p.a)*B ≤ F)
    (inc : |log u - log w| ≤ p.charge B)
    (a : x ≤ u*exp (p.cap F)) (b : y ≤ u*exp (p.cap F)) :
    x+y ≤ w * exp (p.cap B) := by
  refine (add_le_add a b).trans ?_
  rw [← two_mul,← mul_assoc,← exp_log hu,← exp_log hw,
    ← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [(abs_le.mp inc).2,p.decay h g]

end Budget

end
end YMCS.Torus.Vacuum.Comparison
