import MirrorHop
/-!
# Each column costs twenty-six and every fixed level costs exponentially in volume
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

lemma row (i : Axis) (x : Site N) : ∑ y, edge i x y = 1 := by simp [edge]

lemma column (i : Axis) (y : Site N) : ∑ x, edge i x y = 1 := by
  simp [edge,Torus.step,← eq_sub_iff_add_eq]

lemma neighbor_price (i : Axis) (b : State N) : ∑ a, neighbors i a b = 8 := by
  rw [show (∑ a, neighbors i a b) =
    ∑ x : Site N, ∑ _ : Color, ∑ _ : Spin, (edge i x b.1 + edge i b.1 x) from
      by simp only [State,neighbors,Fintype.sum_prod_type]]
  simp only [sum_const,card_univ,Spin,Color,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,sum_add_distrib,row,column]
  norm_num

lemma column_price (b : State N) : ∑ a, tariff a b = 26 := by
  unfold tariff
  rw [sum_add_distrib,Fintype.sum_ite_eq',sum_comm]
  simp [neighbor_price,Axis]
  norm_num

def price (N : Shape) (k : ℤ) : ℝ := ((26:ℝ)^Fintype.card (State N))^k.natAbs

lemma base_size (N : Shape) :
    Size (fun U : Field N => (dirac U).det) ((26:ℝ)^Fintype.card (State N)) :=
  column_size (A:=dirac) entry_size (fun b => (column_price b).le)

theorem determinant_size (N : Shape) (k : ℤ) :
    Size (N:=N) (determinant k) (price N k) := by
  unfold determinant price
  by_cases h : k < 0
  · simp only [if_pos h]
    exact (base_size N).star.power _
  simp only [if_neg h]
  exact (base_size N).power _

lemma exp_price (N : Shape) (k : ℤ) :
    price N k = exp ((4*k.natAbs*log 26) * BulkFree.volume N) := by
  have t := BulkFree.size_volume N
  unfold BulkFree.size at t
  unfold price
  rw [show (4*k.natAbs*log 26) * BulkFree.volume N =
    k.natAbs * ((Fintype.card (State N):ℝ) * log 26) by rw [t]; ring,
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 26)]

#print axioms column_price
#print axioms base_size
#print axioms determinant_size
#print axioms exp_price

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
