import FlowTwin
/-!
# A uniform extensive-squared bound for the signed curvature at physical volume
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

open LocalDet.BulkFree

lemma second_bound (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) :
    |second N k β| ≤ 72 * exp c ^ 2 * (BulkFree.volume N)^2 / β^2 := by
  rw [double_sum]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine le_trans (sum_le_sum fun e _ => (norm_sum_le _ _).trans
    (sum_le_sum fun f _ => pair_bound d p b w e f)) ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Near.places]
  exact le_of_eq (by ring)

lemma slope_bound (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) :
    |Stencil.slope N k β| ≤ BulkFree.volume N * (6*exp c/β) := by
  rw [negative,abs_neg,origin,abs_mul,abs_of_nonneg (volume_nn N)]
  exact mul_le_mul_of_nonneg_left (site_cost d p b w) (volume_nn N)

theorem fluctuation_bound (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) :
    |fluctuation N k β| ≤ 108 * exp c ^ 2 * (BulkFree.volume N)^2 / β^2 := by
  have j := pow_le_pow_left₀ (abs_nonneg _) (slope_bound d p b w) 2
  rw [negative,abs_neg,sq_abs] at j
  rw [fluctuation]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg (energySum k N β))]
  exact (add_le_add (second_bound d p b w) j).trans_eq (by ring)

#print axioms second_bound
#print axioms slope_bound
#print axioms fluctuation_bound

end YMCS.Marked.FiniteLevel.Flow
