import MarkGauge
/-!
# Reflection inequality for the original signed torus amplitude with continuous marks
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

lemma b_le_one (p : Bool) {a : ℝ → ℝ} (lo : ∀ x, 0 ≤ a x) (hi : ∀ x, a x ≤ 1)
    (s : Pattern N) (B : Field N) : c.boundary p a s B ≤ 1 := by
  unfold boundary shared atMark
  refine prod_le_one (fun _ _ => ?_) (fun _ _ => ?_)
  · split_ifs <;> first | exact lo _ | exact zero_le_one
  · split_ifs <;> first | exact hi _ | exact le_rfl

lemma copied (β : ℝ) (p d : Bool) (a : ℝ → ℝ) (s : Pattern N) (B U V : Field N) :
    weighted β p a (c.copy p d s) (c.paste B U V) =
      (c.seamWeight β B * (if d then 1 else c.boundary p a s B)) *
      (c.tile β p a s B U * c.tile β p a s B V) := by
  rw [c.split_full,c.copy_reflect,c.b_copy]
  simp only [tile,half_copy]

theorem pattern_bound (β : ℝ) (k : ℤ) (p d : Bool) {a : ℝ → ℝ} (ha : Continuous a)
    (lo : ∀ x, 0 ≤ a x) (hi : d = true → ∀ x, a x ≤ 1) (s : Pattern N) :
    2 * score β k p a s ≤ score β k p a (c.copy p d s) +
      score β k p a (c.copy p d (s ∘ c.reflectMark p)) := by
  refine c.compare k (w_cont β p ha s) (w_cont _ _ ha _) (w_cont _ _ ha _) fun B => ?_
  have n : 0 ≤ c.seamWeight β B := c.boundary_nn _ (fun _ => (Real.exp_pos _).le) _ _
  refine ⟨c.tile β p a s B,c.tile β p a (s ∘ c.reflectMark p) B,
    c.seamWeight β B * c.boundary p a s B,
    c.seamWeight β B * (if d then 1 else c.boundary p a s B),
    c.tile_cont _ _ ha _ _,c.tile_cont _ _ ha _ _,
    mul_nonneg n (c.boundary_nn p lo s B),mul_le_mul_of_nonneg_left ?_ n,
    c.split_full β p a s B,c.copied β p d a s B,?_⟩
  · split
    · exact c.b_le_one p lo (hi ‹d = true›) s B
    · exact le_rfl
  · intro U V
    rw [c.copied,c.b_flip]

end Cut

end SiteCut

#print axioms SiteCut.Cut.b_le_one
#print axioms SiteCut.Cut.copied
#print axioms SiteCut.Cut.pattern_bound

end FiveBox
end YMCS.Marked.FiniteLevel
