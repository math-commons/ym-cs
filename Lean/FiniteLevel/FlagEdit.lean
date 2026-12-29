import LocalFlag
/-!
# Bound on changing a layer when one plaquette controls the change
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open Torus.WilsonLoop Torus.WilsonLoop.Time MomentCap Mirror
namespace Detour
variable {β r d δ : ℝ} {k : ℤ} {e : Place N} {A B : Layer N i}

def amount (d δ : ℝ) := 2*δ+d*(1+δ)

theorem local_edit (h : Tail N β k r δ) (u : 0 < r)
    (a : 0 < d) (w : A.atSite i = B.atSite i)
    (p : ∀ U, mark true e U < 2*r → ‖A.fn U - B.fn U‖ ≤ d)
    (L : List (Layer N i)) :
    ‖expectation β k (Layer.eval (A::L)) - expectation β k (Layer.eval (B::L))‖ ≤
      amount d δ := by
  have v := discarded h u e (A::L)
  have z := discarded h u e (B::L)
  rw [norm_sub_rev] at z
  have x : ‖retained β k e r (A::L) - retained β k e r (B::L)‖ ≤ d*(1+δ) := by
    rw [retained_eq u a w p,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
    exact mul_le_mul_of_nonneg_left (retained_le h u _ _) a.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (retained β k e r (A::L)) _).trans ?_
  have y := norm_sub_le_norm_sub_add_norm_sub (retained β k e r (A::L))
    (retained β k e r (B::L)) (expectation β k (Layer.eval (B::L)))
  exact (add_le_add v (y.trans (add_le_add x z))).trans_eq (by unfold amount; ring)

lemma tail_nn (h : Tail N β k r δ) (u : 0 < r) : 0 ≤ δ :=
  (norm_nonneg _).trans (h.2 2 [] (0,0) _ (ramp_bad u))

lemma amount_nn (h : Tail N β k r δ) (u : 0 < r) :
    0 ≤ amount (Real.sqrt (4*r)) δ := by
  have := tail_nn h u
  unfold amount
  positivity

#print axioms local_edit
#print axioms amount_nn

end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
