import RectTrace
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
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.HighForm
variable (a : Rect M N)

/-- Sum the whole off-diagonal part of one fiber by the ambient lattice
shell estimate. This loses half the exponent, independently of degree. -/
theorem Rect.log_shell {f : Space2 l M → ℝ} {g : Space2 l N → ℝ}
    (P : Form f) (Q : Form g)
    (q : ∀ x, Q.op (a.diagonalMap l x) = a.diagonalMap l (P.op x))
    (h : Tall m M) {b : ℝ} (r : 0 < b) (p : 0 ≤ C)
    (rows : ∀ i j, exp (b*dist (anchor l N i) (anchor l N j)) *
      ∑ c : Axis, |applyReal Q.symm Real.log (pulse j c) i c| ≤ C) :
    |a.degree*log (LinearMap.det P.op) - log (LinearMap.det Q.op)| ≤
      Fintype.card (Free l N)*(C*highShell l (b/2)*exp (-(b*m/2))) := by
  rw [← log_formula P,← log_formula Q]
  apply a.trace_bound
  intro i
  rw [a.others (functions P.symm Q.symm Real.log q)]
  apply (abs_sum_le_sum_abs ..).trans
  let S := (Gibbs.Sheets.fiber a.slot i).erase i
  let z (j : Free l N) := dist (anchor l N i) (anchor l N j)
  have t : (∑ j ∈ S, exp (-(b/2)*z j)) ≤ highShell l (b/2) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)).trans
      (high_shell (by positivity) i)
  rw [mul_right_comm C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have y := mem_erase.mp hj
  have e : (m:ℝ) ≤ z j :=
    a.far h i j ((Gibbs.Sheets.in_fiber _ _).mp y.2).symm y.1.symm
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (b := C*exp (-(b*z j))) ?_ ?_
  · rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
    exact rows i j
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ p
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left e r.le])

end Repeated

end
end YMCS.Torus.Vacuum.Forest
