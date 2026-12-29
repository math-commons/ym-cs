import MirrorGrowth
/-!
# The invariant paired tube pays for just two links per site plus one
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

lemma wide (d : EvenBox N) : Wide N := by
  intro j
  obtain ⟨n,e⟩ := d j
  rw [e,endIndex]
  omega

lemma paired_rotate (g : Frames N) (U : Field N) :
    paired β k (rotate g U) = paired β k U := by
  rw [paired,paired,determinant_rotated,Torus.gauge,Torus.gauge,energy_rotated]

def freeBill (k : ℤ) (D β V : ℝ) :=
  (3 + 4*k.natAbs*log 2)*V + (2*V+1)*(D+3*log 240+3/2*log β)

theorem paired_tree (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β) (k : ℤ) :
    exp (-freeBill k D β (volume N)) ≤ positive N β k := by
  let u := width β
  have w : 1 ≤ u := (show (1:ℝ) ≤ 240 by norm_num).trans (width_ge b)
  have lo := p.lower u w
  rw [← ball_test] at lo
  let A := exp (-(3 * volume N)) * exp (-(4*k.natAbs*log 2) * volume N)
  have base (U : Field N) (h : 0 < allLinks (ball ((u⁻¹)^2)) U) : A ≤ paired β k U := by
    have e : Near.Close (width β) U := fun j =>
      (in_ball U h j).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
    exact mul_le_mul (action_le b e) (floor_level (good b e) k) (exp_pos _).le (gauge_pos _ _).le
  have t := tree_lower (wide d) (weight_ball ((u⁻¹)^2)) ((exp_pos _).trans_le lo)
    (paired_integrable β k) (paired_nonneg β k) paired_rotate base
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le lo _)
    (show 0 ≤ A by unfold A; positivity)).trans t)
  unfold A u
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,width,
    Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans_le b)).ne',
    Real.log_sqrt (zero_le_one.trans b)]
  push_cast
  unfold freeBill BulkFree.volume
  exact le_of_eq (by congr 1; ring)

#print axioms wide
#print axioms paired_rotate
#print axioms paired_tree

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
