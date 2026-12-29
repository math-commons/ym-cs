import MirrorTree
/-!
# Signed and positive integrals have matching extensive logarithmic powers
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

variable {D : ℝ}
open BulkFree

def pairedBill (k : ℤ) (D β V : ℝ) :=
  freeBill k D β V + (4*k.natAbs*log 26)*V

theorem signed_tree (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β) (k : ℤ) :
    exp (-pairedBill k D β (volume N)) ≤ ‖Z N β k‖ := by
  have u := (paired_tree d p b k).trans (positive_le d β k)
  rw [exp_price] at u
  apply le_of_mul_le_mul_right _ (exp_pos ((4*k.natAbs*log 26) * volume N))
  exact le_trans (le_of_eq (by rw [← Real.exp_add,pairedBill]; congr 1; ring)) u

def tileBill (D β V : ℝ) := 2*(V-1)*(D+3/2*log 4-3/2*log β)

theorem half_upper (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) :
    (∫ U, Torus.gauge (β/2) U ∂prior N) ≤ exp (tileBill D β (volume N)) := by
  have a : 1 ≤ β/4 := by linarith
  have h := p.upper (√(β/4)) (by simpa using Real.sqrt_le_sqrt a)
  rw [one_mul,Real.sq_sqrt (zero_le_one.trans a),Real.log_sqrt (zero_le_one.trans a),
    Real.log_div (by linarith) (by norm_num)] at h
  have v := wilson_upper (wide d) (zero_le_one.trans a)
  rw [show 2 * (β / 4) = β / 2 by ring] at v
  have q : 0 ≤ Vacuum.Slice.normal (β/4) := integral_nonneg fun _ => (exp_pos _).le
  refine (v.trans (pow_le_pow_left₀ q h _)).trans ?_
  rw [← Real.exp_nat_mul,tileBill,BulkFree.volume,← Node.count]
  push_cast
  exact le_of_eq (by congr 1; ring)

#print axioms signed_tree
#print axioms half_upper

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
