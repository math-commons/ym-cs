import CutLengthGrowth
/-!
# Centering the actual transform and bounding its analytic error
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}

theorem outer (u : ready N β) (p : Prices 1 D) (k : ℤ) (v : 0 < t)
    (q : t ≤ BulkFree.volume N) (a : ‖z‖ ≤ t) :
    ‖discrepancy N k β (Mirror.fee k D) z‖ ≤ exp (t/4) * exp (2*t) + 1 := by
  rw [discrepancy]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_mul]
  have h : ‖indexAt N k β (Mirror.fee k D) 1‖ ≤ 2 := (regular u p k).cost 1
  refine add_le_add (mul_le_mul (response_bound u p k v q a)
    ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_))
    (norm_nonneg _) (exp_pos _).le) le_rfl
  rw [norm_neg,norm_mul]
  exact mul_le_mul h a (norm_nonneg _) (by norm_num)

lemma log_form (u : ready N β) (p : Prices 1 D) (k : ℤ) (a : ‖z‖ ≤ 1) :
    discrepancy N k β (Mirror.fee k D) z =
      Complex.exp (Micro.jump N k β ((widthAt N β (Mirror.fee k D):ℂ)*z) -
        Micro.affine (Micro.jump N k β) (widthAt N β (Mirror.fee k D)) z) - 1 := by
  have b : 0 < β := by linarith only [u.2.1]
  let c := Mirror.fee k D
  have e : ‖(widthAt N β c:ℂ)*z‖ ≤
      Mirror.Perturb.radius β c (univ : Finset (Place N)).card := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (width_pos _ b _),Micro.price_id]
    exact mul_le_of_le_one_right (width_pos _ b _).le a
  have f : responseAt N k β c z ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (separation u.1 u.2.1 p (Mirror.fund p k u.2.2) e))
  have s : Micro.affine (Micro.jump N k β) (widthAt N β c) z = indexAt N k β c 1 * z :=
    (congrArg (· + indexAt N k β c 1 * z) (zeroth N k b.le c)).trans (zero_add _)
  rw [discrepancy,s,sub_eq_add_neg _ (indexAt N k β c 1 * z),Complex.exp_add]
  change _ = Complex.exp (Complex.log (responseAt N k β c z)) * _ - _
  rw [Complex.exp_log f]

#print axioms outer
#print axioms log_form

end Halving

end YMCS.Marked.FiniteLevel.Flow
