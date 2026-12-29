import SourceEnvelope
/-!
# A common exponential perturbation at complex coupling
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}
open Torus.WilsonLoop.Time.Ribbon Layer
namespace Perturb
variable {D c r : ℝ} {u : C(ℝ,ℂ)} {S : Finset (Place N)} {z : ℂ}

def diffExp (z : ℂ) : C(ℝ,ℂ) := ⟨fun x => Complex.exp (z*x) - 1,by fun_prop⟩

lemma chord_exp (a : 0 ≤ r) (b : r ≤ 1) (x : ℝ) :
    exp (r*x) - 1 ≤ r * exp x := by
  have t := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ (0:ℝ)) a
    (sub_nonneg.mpr b) (by ring : r + (1-r) = 1)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,Real.exp_zero] at t
  linarith only [t,a]

lemma difference_le (h : ‖z‖ ≤ r * (β/2)) (a : 0 ≤ r) (b : r ≤ 1)
    (t : 0 ≤ x) : ‖diffExp z x‖ ≤ r * exp (β/2*x) := by
  have v : ‖Complex.exp (z*x) - 1‖ ≤ exp ‖z*x‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (z*x) 1
  have e : ‖z*x‖ ≤ r*(β/2*x) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h t
  exact v.trans ((sub_le_sub (Real.exp_le_exp.mpr e) le_rfl).trans (chord_exp a b _))

theorem pieces (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (hr : 0 < r) (a : r ≤ 1) (h : ‖z‖ ≤ r * (β/2))
    (S : Finset (Place N)) :
    Controlled β k ((r*(exp c * 4))^S.card) (∏ e ∈ S, osc (diffExp z) e) :=
  complex_bound d b p w hr (fun _ t => difference_le h hr.le a t) S

#print axioms chord_exp
#print axioms difference_le
#print axioms pieces

end Perturb

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
