import WilsonSpaceTorusWindows
/-!
# Lipschitz continuity with respect to normalized spatial sampling
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


theorem stencil_perturb {A : Type} [Fintype A] {f g u v : A → ℂ}
    {M : ℝ} {K : A → A → ℂ} (h : ∀ x y, ‖K x y‖ ≤ M)
    (s : 0 ≤ M) (a : ∑ x, ‖g x‖ ≤ 1) (b : ∑ x, ‖u x‖ ≤ 1) :
    ‖stencil f g K - stencil u v K‖ ≤ (∑ x, ‖f x-u x‖)*M + (∑ y, ‖g y-v y‖)*M := by
  have e : stencil f g K - stencil u v K = stencil (f-u) g K + stencil u (g-v) K := by
    simp only [stencil,Pi.sub_apply,map_sub,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (stencil_bound K h).trans (mul_le_mul_of_nonneg_right ?_ s)
    exact mul_le_of_le_one_right (by positivity) a
  refine (stencil_bound K h).trans (mul_le_mul_of_nonneg_right ?_ s)
  exact mul_le_of_le_one_left (by positivity) b

theorem sample_estimate {K : Plane.Base N → Plane.Base N → ℂ}
    {M : ℝ} (h : ∀ x y, ‖K x y‖ ≤ M) (s : 0 ≤ M) (f g u v : Window) :
    ‖stencil (sample N f) (sample N g) K - stencil (sample N u) (sample N v) K‖ ≤
      (dist f u + dist g v) * M := by
  rw [add_mul]
  exact (stencil_perturb h s (sample_mass N g) (sample_mass N u)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (sample_lip N f u) s)
      (mul_le_mul_of_nonneg_right (sample_lip N g v) s))

#print axioms stencil_perturb
#print axioms sample_estimate
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
