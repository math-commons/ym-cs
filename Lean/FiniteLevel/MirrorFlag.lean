import MirrorExpansion
/-!
# A single local flag in an arbitrary product of spatial and link insertions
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

open Layer MomentCap
variable {r t D : ℝ} {a : ℝ → ℝ}

theorem flagged (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : t + toll k D β ≤ margin β k * r) (u : Bad a r) (L : List (Layer N i))
    (F : Sources N) (S : Finset (Place N)) :
    ‖expectation β k (fun U => (Layer.eval L U * F.eval U) *
      ↑(∏ e ∈ S, a (mark true e U)))‖ ≤ exp (-(t * S.card)) := by
  have z := (exp_pos _).trans_le (signed_lower d p b k)
  rw [expectation,norm_div,div_le_iff₀ z]
  simp_rw [← mul_assoc]
  simpa only [Layer.term,← mul_assoc] using Mirror.suppression d p b w h u L F S

def Tail (N : Shape) (β : ℝ) (k : ℤ) (r δ : ℝ) :=
  EvenBox N ∧ ∀ (i : Axis) (L : List (Layer N i)) (e : Place N)
    (a : ℝ → ℝ), Bad a r →
    ‖expectation β k (fun U => Layer.eval L U * (a (mark true e U):ℂ))‖ ≤ δ

theorem flag (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : t + toll k D β ≤ margin β k * r) : Tail N β k r (exp (-t)) := by
  refine ⟨d,fun i L e a u => ?_⟩
  simpa [unitSources,Sources.eval] using flagged d p b w h u L (unitSources N) {e}

lemma tail_price (k : ℤ) (D : ℝ) (m : ℕ) :
    ∀ᶠ β : ℝ in atTop, request m β + toll k D β ≤ margin β k * radiusAt m β := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (flatCost k D)),
    eventually_ge_atTop (2*(k.natAbs:ℝ)*curvatureCost),eventually_gt_atTop 1] with β a v b
  have u := zero_lt_one.trans b
  have y := Real.log_pos b
  have g : (1/2:ℝ)*β ≤ margin β k := by unfold margin; linarith only [v]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g (radius_pos m b).le)
  rw [radiusAt,show 1/2*β*((200+8*(m:ℝ))*log β/β) =
    1/2*((200+8*(m:ℝ))*log β) by field_simp]
  unfold request toll
  push_cast
  linarith only [a,y]

theorem tails (k : ℤ) (m : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, EvenBox N →
      Tail N β k (radiusAt m β) (1 / β^(4*m+2)) := by
  obtain ⟨D,p⟩ := prices (show (0:ℝ)<1 by norm_num)
  filter_upwards [tail_price k D m,eventually_gt_atTop 1,
    eventually_ge_atTop ((k.natAbs:ℝ)*curvatureCost)] with β h b w N d
  have z := flag d p b.le (sub_nonneg.mpr w) h
  rw [request,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans b)] at z
  rwa [one_div]

#print axioms flagged
#print axioms flag
#print axioms tail_price
#print axioms tails

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
