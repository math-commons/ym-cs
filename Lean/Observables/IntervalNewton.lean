import IntervalTransfer

/-!
# Extrapolate across a longer empty gap

The scalar approximation is the existing ShortTrace Newton estimate.
Here its inputs are reorganized as one polynomial for a complex insertion.
No positivity of the inserted word is required.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {T : Mat I} {c : ℝ}

variable {δ : ℝ} {ι : Type}

open Polynomial

def newton (n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ range (3*n+1), if i ≤ 2*n then
    Polynomial.C (((3*n).choose i):ℝ) * (Polynomial.X-Polynomial.C 1)^i else 0

lemma newton_degree (n : ℕ) : (newton n).natDegree < 2*n+1 := by
  apply Nat.lt_succ_of_le
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  split
  next h =>
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    exact h
  simp

lemma newton_eval (n : ℕ) (x : ℝ) :
    x^(2*n) * (newton n).eval x = ShortTrace.truncate (fun i => x^i) (2*n) n := by
  rw [newton,eval_finsetSum,mul_sum,ShortTrace.truncate]
  apply sum_congr rfl
  intro i _
  split
  · rw [ShortTrace.point,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C]
    ring
  rw [eval_zero,mul_zero]

def coeffAt (n i : ℕ) : ℝ := if i = 2*n+1 then 1 else -(newton n).coeff i

def freeAt (r d n i : ℕ) := r+(if i = 2*n+1 then 5*n else 2*n+i)*d

lemma series_eval (n : ℕ) (x : ℝ) :
    ∑ i ∈ range (2*n+1), (newton n).coeff i * x^i = (newton n).eval x :=
  (eval_eq_sum_range' (newton_degree n) _).symm

lemma extrapolation (r d n : ℕ) (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) :
    |∑ i ∈ range (2*n+1+1), coeffAt n i * x^(freeAt r d n i)| ≤ (1/2)^n*x^r := by
  let y := x^d
  have w : |y^(5*n) - y^(2*n)*(newton n).eval y| ≤ (1/2)^n := by
    rw [newton_eval,show 5*n = 2*n+3*n by omega]
    simpa only [pow_zero,one_mul] using ShortTrace.approx_power
      (pow_nonneg h.1 d) (pow_le_one₀ h.1 h.2) (u := 0) (q := 2*n) (k := n) (by omega)
  have e : ∑ i ∈ range (2*n+1), coeffAt n i * x^(freeAt r d n i) =
      -(x^r * (y^(2*n)*(newton n).eval y)) := by
    rw [← series_eval,mul_sum,mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i v
    have z := (mem_range.mp v).ne
    simp only [coeffAt,freeAt,if_neg z,pow_add,mul_comm (2*n+i) d,pow_mul,y]
    ring
  rw [sum_range_succ,e,coeffAt,freeAt,if_pos rfl,if_pos rfl,one_mul,pow_add,
    mul_comm (5*n) d,pow_mul x d,neg_add_eq_sub,← mul_sub,abs_mul,
    abs_of_nonneg (pow_nonneg h.1 _),mul_comm]
  exact mul_le_mul_of_nonneg_right w (pow_nonneg h.1 r)

def forecast (n : ℕ) (f : ℕ → ℂ) :=
  ∑ i ∈ range (2*n+1), ((newton n).coeff i:ℂ) * f i

lemma record_eq (r d n : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range (2*n+1+1), (coeffAt n i:ℂ) * f (freeAt r d n i) =
      f (r+5*n*d) - forecast n (fun i => f (r+(2*n+i)*d)) := by
  rw [sum_range_succ,coeffAt,freeAt,if_pos rfl,if_pos rfl,Complex.ofReal_one,one_mul,
    add_comm,sub_eq_add_neg,forecast,← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun i v => ?_)
  simp only [coeffAt,freeAt,if_neg (mem_range.mp v).ne,Complex.ofReal_neg,neg_mul]

theorem integral_forecast {F : Input → ℂ} (h : Estimate β k t u v m F D)
    (b : 0 ≤ β) (p : 0 < t) (g : 0 < r) (d n : ℕ) :
    let f := fun s => normalTrace β k t u v (m+s) F
    ‖f (r+5*n*d) - forecast n (fun i => f (r+(2*n+i)*d))‖^2 ≤
      D * ((1/2)^n * weight β k t u v r)^2 := by
  dsimp only
  rw [← record_eq r d n (fun s => normalTrace β k t u v (m+s) F)]
  exact integral_poly h b p g _ _ _ (fun i _ => by unfold freeAt; omega)
    (extrapolation r d n)

#print axioms newton_degree
#print axioms newton_eval
#print axioms series_eval
#print axioms extrapolation
#print axioms record_eq
#print axioms integral_forecast

end YMCS.Marked.XJ.Match.GapContinuation
