import GaugeEstimate

open Matrix Finset Filter Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells YMCS.FourierMinimum
noncomputable section
variable {M : Shape} {β : ℝ} {C : Cov M}

namespace Density

abbrev Link (M : Shape) := Site M × Axis
def point (u : Angle M) (e : Link M) := spike e.1 e.2 (u e.1 e.2)

theorem sum_points (u : Angle M) : ∑ i, point u i = u := by
  funext x i
  rw [Fintype.sum_prod_type]
  simp [point,spike]

lemma normalized_sum {I : Type} (s : Finset I) (f : I → Angle M) :
    normalized β (∑ i ∈ s, f i) = ∑ i ∈ s, normalized β (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    funext p i
    simp [normalized,coeff]
  | insert i s h ih => rw [sum_insert h,normalized_add,ih,sum_insert h]

lemma current_sum (hc : Positive C) {I : Type} (s : Finset I) (f : I → Data M) :
    current C (∑ i ∈ s, f i) = ∑ i ∈ s, current C (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    funext p i
    simp [current_apply hc]
  | insert i s h ih => rw [sum_insert h,current_add hc,ih,sum_insert h]

lemma pair_sum {I : Type} (s : Finset I) (a b : I → Data M) :
    pair (∑ i ∈ s, a i) (∑ j ∈ s, b j) = ∑ i ∈ s, ∑ j ∈ s, pair (a i) (b j) := by
  conv_rhs => rw [sum_comm]
  simp only [pair,Finset.sum_apply,map_sum,sum_mul,mul_sum,Complex.re_sum]
  conv_lhs =>
    arg 2
    ext p
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  conv_lhs =>
    arg 2
    ext p
    rw [sum_comm]
  rw [sum_comm]

theorem single_pair (hc : Positive C) (hb : 0 < β) (u : Angle M) (e f : Link M) :
    pair (normalized β (point u e)) (current C (normalized β (point u f))) =
      β * (u f.1 f.2 * conj (u e.1 e.2) * kernel C (f.1-e.1) e.2 f.2).re := by
  have p (a b : ℂ) : (a*conj b).re = (b*conj a).re := by
    simp [Complex.mul_re]; ring
  rw [pair]
  simp_rw [p (normalized β (point u e) _ _) (current C _ _ _)]
  unfold point
  simp_rw [single_term hc hb]
  rw [← Complex.re_sum,← sum_div,← mul_sum,kernel,rowCoef,← Complex.re_ofReal_mul β]
  congr 2
  ring

theorem position (hc : Positive C) (hb : 0 < β) (u : Angle M) :
    value β C u = ∑ e : Link M, ∑ f : Link M,
      β * (u f.1 f.2 * conj (u e.1 e.2) * kernel C (f.1-e.1) e.2 f.2).re := by
  have e : normalized β u = ∑ i, normalized β (point u i) := by
    rw [← normalized_sum,sum_points]
  rw [value,← Schur.self hc,e,current_sum hc,pair_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => single_pair hc hb u i j

end Density
end
end YMCS.Torus.Schur.Window
