import CutLaw

/-!
# The cost of averaging cut-dependent effects
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Matrix
open scoped ComplexOrder MatrixOrder
open Strip.Cutoff
variable {ι I : Type} [Fintype ι] [Fintype I]
  {p : ι → ℝ} {P F D : ι → Matrix I I ℂ}
  {A B C : Matrix I I ℂ} {c v ε : ℝ} {r : ℕ}

def fluct (p : ι → ℝ) (P : ι → Matrix I I ℂ) :=
  ∑ x, p x * ((P x - avg p P) * (P x - avg p P)).trace.re

variable [DecidableEq I]

def softness (p : ι → ℝ) (P : ι → Matrix I I ℂ) :=
  ∑ x, p x * ((1-P x)*P x).trace.re

omit [DecidableEq I] in
theorem matrix_variance (h : Law p) (P : ι → Matrix I I ℂ) :
    fluct p P = (∑ x, p x * (P x * P x).trace.re) -
      (avg p P * avg p P).trace.re := by
  have e (x : ι) :
      ((P x - avg p P)*(P x - avg p P)).trace.re =
      (P x*P x).trace.re - (P x*avg p P).trace.re -
      (avg p P*P x).trace.re + (avg p P*avg p P).trace.re := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
    ring
  simp only [fluct,e]
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [← tr_avg_mul,← tr_mul_avg,← sum_mul,h.total]
  ring

theorem cost_split (h : Law p) (P : ι → Matrix I I ℂ) :
    ((1-avg p P)*avg p P).trace.re = softness p P + fluct p P := by
  rw [matrix_variance h]
  simp only [softness,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,
    mul_sub,sum_sub_distrib,← tr_avg]
  ring

/-- The trace budget is imposed only on average. A local residual D
allows directions outside the cap c P, including at eigenvalue crossings. -/
structure Cover (p : ι → ℝ) (P F D : ι → Matrix I I ℂ) (c : ℝ) (r : ℕ) : Prop where
  law : Law p
  positive : ∀ x, (P x).PosSemidef
  bounded : ∀ x, (1-P x).PosSemidef
  budget : (avg p P).trace.re ≤ r
  price : 0 ≤ c
  residual : ∀ x, (D x).PosSemidef
  cap : ∀ x, ((c:ℂ) • P x + D x - F x).PosSemidef

def bill (p : ι → ℝ) (P D : ι → Matrix I I ℂ) (c v : ℝ) :=
  (avg p D).trace.re + c*(softness p P + v)

theorem Cover.loss (s : Cover p P F D c r) (b : fluct p P ≤ v) :
    ((1-avg p P)*avg p F).trace.re ≤ bill p P D c v := by
  have a := avg_psd s.law s.positive
  have e := avg_effect s.law s.bounded
  have d := sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left
    (local_defect a e (s.residual x) (s.cap x)) (s.law.pos x)
  simp only [mul_add,sum_add_distrib,mul_left_comm (p _) c] at d
  rw [← mul_sum,← tr_mul_avg,← tr_mul_avg,← tr_avg,cost_split s.law] at d
  exact d.trans (by unfold bill; linarith only [mul_le_mul_of_nonneg_left b s.price])

omit [DecidableEq I] in
lemma tr_square (b : A.IsHermitian) :
    (A*A).trace.re = ∑ i, ∑ j, ((A i j).re^2+(A i j).im^2) := by
  have k : (A*Aᴴ).trace.re = ∑ i, ∑ j, ((A i j).re^2+(A i j).im^2) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,
      Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_re,Complex.conj_re,
      Complex.conj_im,mul_neg,sub_neg_eq_add,sq]
  rwa [b.eq] at k

#print axioms matrix_variance
#print axioms cost_split
#print axioms Cover.loss
#print axioms tr_square

end YMCS.Five.Exterior.Slab.Integrated
