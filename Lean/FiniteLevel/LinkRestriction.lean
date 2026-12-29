import PatternMax
/-!
# The signed Wilson integral dominates every product of scalar link restrictions
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

lemma link_wall (d : EvenBox N) (e : Place N) :
    ∃ c : Cut N, c.zone true false e := by
  obtain ⟨x,i⟩ := e
  obtain ⟨j,t⟩ : ∃ j : Axis, i ≠ j := (by decide : ∀ i : Axis, ∃ j : Axis, i ≠ j) i
  obtain ⟨n,p⟩ := d j
  let c : Cut N := ⟨j,x j,n,p⟩
  refine ⟨c,?_⟩
  change c.wall (decide (i = j)) x
  exact ⟨decide_eq_false t, Or.inl (by simp [Cut.height,Cut.coord,c])⟩

theorem link_restriction (d : EvenBox N) (β : ℝ) (k : ℤ) {a : ℝ → ℝ}
    (ha : Continuous a) (lo : ∀ x, 0 ≤ a x) (hi : ∀ x, a x ≤ 1) (s : Pattern N) :
    score β k false a s ≤ ‖Z N β k‖ := by
  obtain ⟨t,m,u⟩ := least_max (score (N:=N) β k false a)
  suffices h : t = fun _ => false by
    simpa only [h,empty_score] using m s
  funext e
  by_contra r
  have a' : t e = true := Bool.eq_true_of_not_eq_false r
  obtain ⟨c,b⟩ := link_wall d e
  obtain ⟨x,y⟩ := stable m (c.pattern_bound β k false true ha lo (fun _ => hi) t)
  have q := c.drop_count a' b
  have := u _ x
  have := u _ y
  omega

theorem link_product (d : EvenBox N) (β : ℝ) (k : ℤ) {a : ℝ → ℝ}
    (ha : Continuous a) (lo : ∀ x, 0 ≤ a x) (hi : ∀ x, a x ≤ 1) :
    ‖∫ U, density β k U * ↑(∏ e, a (Vacuum.defect (U e))) ∂prior N‖ ≤ ‖Z N β k‖ := by
  refine le_trans (le_of_eq ?_) (link_restriction d β k ha lo hi (fun _ => true))
  unfold score amplitude
  apply congrArg norm
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [weighted,product,atMark,mark,↓reduceIte,Bool.false_eq_true,density,
    Complex.ofReal_mul]
  ring

end SiteCut

#print axioms SiteCut.link_wall
#print axioms SiteCut.link_restriction
#print axioms SiteCut.link_product

end FiveBox
end YMCS.Marked.FiniteLevel
