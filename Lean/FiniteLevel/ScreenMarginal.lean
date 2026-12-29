import ScreenDual
import LoopUncut
/-!
# Normalized time-zero densities and the two exact spatial insertions
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
open Torus.Bridge Wall MomentCap
variable {d : ℕ} (e : (N 2).val = Wall.twice d + 1) (l : ℕ) (β r : ℝ)

def marginalAt (X : Plane.Links N) :=
  fixed e l β r X / capped N β l (ramp r)

lemma marginalAt_cont : Continuous (marginalAt e l β r) :=
  (fixed_cont e l β r).div_const _

lemma of_test {f : Plane.Links N → ℂ} (c : Continuous f) :
    regular β l r (fun U => f (Plane.links e U 0)) =
      ∫ X, f X * marginalAt e l β r X ∂Plane.sides N := by
  have t : filtered β l (ramp r) (fun U => f (Plane.links e U 0)) = probe e l β r f := by
    apply integral_congr_ae
    refine Eventually.of_forall fun U => ?_
    simp only [admitted]
    ring
  rw [regular,t,disintegrate e l β r c,← integral_div]
  simp only [marginalAt,mul_div_assoc]

lemma full_test {f : Plane.Links N → ℂ} (c : Continuous f) :
    expectation β l (fun U => f (Plane.links e U 0)) =
      ∫ X, f X * marginalAt e l β 2 X ∂Plane.sides N := by
  rw [WilsonLoop.unrestricted e l β c,← integral_div]
  simp only [marginalAt,WilsonLoop.full_Z,WilsonLoop.total_real e,mul_div_assoc]

lemma difference_test {f : Plane.Links N → ℂ} (c : Continuous f) :
    regular β l r (fun U => f (Plane.links e U 0)) -
      expectation β l (fun U => f (Plane.links e U 0)) =
      ∫ X, f X * (marginalAt e l β r X - marginalAt e l β 2 X) ∂Plane.sides N := by
  rw [of_test e l β r c,full_test e l β c]
  simp_rw [mul_sub]
  exact (integral_sub
    ((c.mul (marginalAt_cont e l β r)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((c.mul (marginalAt_cont e l β 2)).integrable_of_hasCompactSupport (.of_compactSpace _))).symm

#print axioms marginalAt_cont
#print axioms of_test
#print axioms full_test
#print axioms difference_test
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
