import EvenBareCompare
/-!
# Reflection of any continuous nonnegative plaquette mark for the paired law
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut

open Torus MeasureTheory Filter Real
open scoped Topology ComplexOrder
variable {N : Shape}

def pairedScore (β : ℝ) (k : ℤ) (p : Bool) (a : ℝ → ℝ) (s : Pattern N) :=
  ‖pairedAmp k (weighted β p a s)‖

namespace Cut
variable (c : Cut N)
theorem pairedPattern (β : ℝ) (k : ℤ) (p d : Bool) {a : ℝ → ℝ} (ha : Continuous a)
    (lo : ∀ x, 0 ≤ a x) (hi : d = true → ∀ x, a x ≤ 1) (s : Pattern N) :
    2 * pairedScore β k p a s ≤ pairedScore β k p a (c.copy p d s) +
      pairedScore β k p a (c.copy p d (s ∘ c.reflectMark p)) := by
  refine c.pairedCompare k (w_cont β p ha s) (w_cont _ _ ha _) (w_cont _ _ ha _) fun B => ?_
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

theorem pairedCopy (c : Cut N) {β : ℝ} {k : ℤ} {p : Bool} {a : ℝ → ℝ}
    (ha : Continuous a) (lo : ∀ x, 0 ≤ a x) {s : Pattern N}
    (h : Maximal (pairedScore β k p a) s) :
    Maximal (pairedScore β k p a) (c.copy p false s) :=
  (stable h (c.pairedPattern β k p false ha lo (by simp) s)).1

#print axioms Cut.pairedPattern
#print axioms pairedCopy

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
