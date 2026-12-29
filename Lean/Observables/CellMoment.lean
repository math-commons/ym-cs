import CellTravel

/-!
# A uniform first moment of the actual Schur kernel
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
variable {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)}

open Schur.Window
variable (D : Schur.Cov M)

open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {y : Site M}
    {a b : Row M} {q r : ℝ} {N : Shape}

variable {γ J μ K : ℝ}


def spanAt (y z : Site M) := dist (locate y) (locate (y+z))

def moment (γ J : ℝ) := (J * (4 / γ)) * RootCount.price 3 (γ/2) 0

lemma absorb (pg : 0 < γ) (hr : r ≤ γ/4) {d : ℝ} (hd : 0 ≤ d) :
    Real.exp (-γ*d) * (d * Real.exp (r*d)) ≤ 4/γ * Real.exp (-(γ/2)*d) := by
  have e : γ/4*d ≤ Real.exp (γ/4*d) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have t : d ≤ 4/γ * Real.exp (γ/4*d) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 4/γ))
    exact le_of_eq (by field_simp)
  rw [mul_left_comm,← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right t (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hr hd]

lemma moment_bound (pg : 0 < γ) (pj : 0 < J) (hr : r ≤ γ/4)
    (w : VacuumDensity.Bound D γ J) (y : Site M) (j : Axis) :
    ∑ h, ∑ z, |(kernel D z j h).re| * (spanAt y z * Real.exp (r * spanAt y z)) ≤
      moment γ J := by
  have g (h : Axis) (z : Site M) :
      |(kernel D z j h).re| * (spanAt y z * Real.exp (r * spanAt y z)) ≤
       J * (4/γ) * Real.exp (-(γ/2) * spanAt y z) := by
    have b := w y (y+z) j h
    rw [add_sub_cancel_left,dist_comm] at b
    have hn : 0 ≤ spanAt y z := dist_nonneg
    refine (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans b)
      (by positivity : 0 ≤ spanAt y z * Real.exp (r * spanAt y z))).trans ?_
    rw [mul_assoc,mul_assoc J]
    exact mul_le_mul_of_nonneg_left (absorb pg hr hn) pj.le
  refine (sum_le_sum (s := univ) fun h _ => sum_le_sum (s := univ) fun z _ => g h z).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ J*(4/γ))
  have e := VacuumDensity.count pg y
  rw [Fintype.sum_prod_type,sum_comm] at e
  refine le_trans (le_of_eq ?_) e
  apply sum_congr rfl
  intro h _
  exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z => rfl

#print axioms absorb
#print axioms moment_bound

end YMCS.Descent.Stokes
