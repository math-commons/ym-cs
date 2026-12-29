import MirrorGrowth
import LoopTimeDetour
/-!
# Isolating one plaquette against arbitrary spectator layers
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

def keep (e : Place N) (r : ℝ) (U : Field N) : ℂ := 1 - (ramp r (mark true e U) : ℂ)
def retained (β : ℝ) (k : ℤ) (e : Place N) (r : ℝ) (L : List (Layer N i)) :=
    expectation β k (fun U => Layer.eval L U * keep e r U)

lemma keep_cont (e : Place N) (u : 0 < r) : Continuous (keep e r) :=
  continuous_const.sub (Complex.continuous_ofReal.comp ((ramp_bad u).cont.comp (mark_cont _ e)))

lemma discarded (h : Tail N β k r δ) (u : 0 < r) (e : Place N) (L : List (Layer N i)) :
    ‖expectation β k (Layer.eval L) - retained β k e r L‖ ≤ δ := by
  erw [retained,split_expectation β k (Layer.continuous L) ((Layer.continuous L).mul (keep_cont e u))]
  simpa only [Pi.mul_apply,keep,mul_sub,mul_one,sub_sub_cancel] using h.2 i L e _ (ramp_bad u)

lemma retained_le (h : Tail N β k r δ) (u : 0 < r) (e : Place N) (L : List (Layer N i)) :
    ‖retained β k e r L‖ ≤ 1 + δ := by
  have z := discarded h u e L
  rw [norm_sub_rev] at z
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add z (Layer.expectation_bound h.1 β k L))

lemma retained_eq (u : 0 < r) (a : 0 < d) (w : A.atSite i = B.atSite i)
    (p : ∀ U, mark true e U < 2*r → ‖A.fn U - B.fn U‖ ≤ d)
    (L : List (Layer N i)) :
    retained β k e r (A::L) - retained β k e r (B::L) =
      d * retained β k e r (difference a w :: L) := by
  unfold retained
  erw [split_expectation β k ((Layer.continuous (A::L)).mul (keep_cont e u))
    ((Layer.continuous (B::L)).mul (keep_cont e u))]
  unfold expectation
  rw [← mul_div_assoc,← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases g : mark true e U < 2*r
  · simp only [Pi.mul_apply,Layer.cons,difference]
    conv_lhs => rw [← sub_mul,← sub_mul,clip_recovers a (p U g)]
    ring
  simp [keep,ramp_one u (le_of_not_gt g)]

#print axioms discarded
#print axioms retained_le
#print axioms retained_eq

end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
