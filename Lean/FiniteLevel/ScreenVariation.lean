import ScreenMarginal
/-!
# A total variation estimate for the complete spatial slice on the signed regulator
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
variable {d : ℕ} (e : (N 2).val = Wall.twice d + 1) {l : ℕ} {β : ℝ} {m n : ℕ}

theorem variation (a : Control N β l m n) :
    (∫ X, ‖marginalAt e l β (radiusAt m β) X - marginalAt e l β 2 X‖ ∂Plane.sides N)
      ≤ 24 / β^(4*n+2) := by
  apply dual (show Continuous (fun X =>
    marginalAt e l β (radiusAt m β) X - marginalAt e l β 2 X) from
      (marginalAt_cont _ _ _ _).sub (marginalAt_cont _ _ _ _))
  intro f c b
  rw [← difference_test e l β (radiusAt m β) c]
  have z := a.estimate [ofPlane e 0 f c b]
  have g : Layer.eval [ofPlane e 0 f c b] = fun U => f (Plane.links e U 0) := by
    funext U
    rw [Layer.cons,Layer.nil,mul_one]
    rfl
  rwa [g] at z

lemma against (a : Control N β l m n) {M : ℝ} (p : 0 ≤ M)
    {f : Plane.Links N → ℂ} (b : ∀ X, ‖f X‖ ≤ M) :
    ‖∫ X, f X * (marginalAt e l β (radiusAt m β) X - marginalAt e l β 2 X) ∂Plane.sides N‖
      ≤ M * (24 / β^(4*n+2)) := by
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (variation e a) p))
  rw [← integral_const_mul]
  have t := (marginalAt_cont e l β (radiusAt m β)).sub (marginalAt_cont e l β 2)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((continuous_const.mul t.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun X => ?_)
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (b X) (norm_nonneg _)

theorem event (a : Control N β l m n) (s : Set (Plane.Links N)) :
    ‖∫ X in s, marginalAt e l β (radiusAt m β) X - marginalAt e l β 2 X ∂Plane.sides N‖
      ≤ 24 / β^(4*n+2) := by
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral (μ:=Plane.sides N) (s:=s)
      (((marginalAt_cont e l β (radiusAt m β)).sub (marginalAt_cont e l β 2)).norm.integrable_of_hasCompactSupport
        (.of_compactSpace _)) (ae_of_all _ fun _ => norm_nonneg _)).trans (variation e a))

#print axioms variation
#print axioms against
#print axioms event
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
