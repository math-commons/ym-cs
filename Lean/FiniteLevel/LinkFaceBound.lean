import LinkSourceSplit
/-!
# Retain the bad plaquettes on the wall and erase the complex link labels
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

namespace Cut
variable (c : Cut N)

theorem link_face (β : ℝ) (k : ℤ) (F : Sources N) {a : ℝ → ℝ} (ha : Continuous a)
    (lo : ∀ x, 0 ≤ a x) (s : Pattern N) (l : Labels N) :
    2 * markScore β k a F s l ≤ markScore β k a F (c.copy true false s) (c.duplicate l) +
      markScore β k a F (c.copy true false (s ∘ c.reflectMark true))
        (c.duplicate (c.flipLabels l)) := by
  refine c.comparisonC k (observed_cont β F ha s l) (observed_cont β F ha _ _)
    (observed_cont β F ha _ _) fun B => ?_
  have e : 0 ≤ c.seamWeight β B :=
    c.boundary_nn _ (fun _ => (Real.exp_pos _).le) _ _
  have p := mul_nonneg e (c.boundary_nn true lo s B)
  refine ⟨c.state β F a s l B,c.state β F a (s ∘ c.reflectMark true) (c.flipLabels l) B,
    ↑(c.seamWeight β B * c.boundary true a s B) * c.wallFactor F l B,
    c.seamWeight β B * c.boundary true a s B,c.state_cont _ _ ha _ _ _,
    c.state_cont _ _ ha _ _ _,?_,c.split_observed β F s l B,
    c.duplicate_observed β F s l B,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
    exact mul_le_of_le_one_right p (c.wall_norm F l B)
  · intro U V
    rw [c.duplicate_observed,c.b_flip]

end Cut

end SiteCut

#print axioms SiteCut.Cut.link_face

end FiveBox
end YMCS.Marked.FiniteLevel
