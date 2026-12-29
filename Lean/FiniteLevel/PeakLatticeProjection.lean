import PeakLatticeStable
/-!
# The skew projection is contractive and extracts the sine plaquette
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
def project : Block →ₗ[ℝ] Block where
  toFun X := (1/2:ℝ) • (X-star X)
  map_add' X Y := by rw [star_add]; module
  map_smul' c X := by
    change (1/2:ℝ) • (c • X - star (c • X)) = c • (1/2:ℝ) • (X-star X)
    rw [star_smul,star_trivial]; module

lemma project_le (X : Block) : ‖project X‖ ≤ ‖X‖ := by
  change ‖(1/2:ℝ) • (X-star X)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [norm_sub_le X (star X),norm_star X]

lemma project_sine (g : SU) : project (g.val-1) = Colour.lie (sine g) := by
  rw [sine_lie]
  change (1/2:ℝ) • (g.val - 1 - star (g.val-1)) = _
  rw [star_sub,star_one,show star g.val = (g⁻¹).val from rfl,
    show (g⁻¹).val = g.val.trace.re • (1:Block) - g.val from eq_sub_of_add_eq (Torus.trace_scalar g)]
  module

theorem sine_inv (g : SU) : sine g⁻¹ = -sine g := by
  apply Colour.faithful
  rw [← neg_one_smul ℝ (sine g),Colour.times,neg_one_smul,← project_sine,← project_sine]
  change (1/2:ℝ) • (star g.val - 1 - star (star g.val-1)) =
    -((1/2:ℝ) • (g.val - 1 - star (g.val-1)))
  rw [star_sub,star_one,star_star,star_sub,star_one]
  module

#print axioms project_le
#print axioms project_sine
#print axioms sine_inv

end YMCS.Peak.Lattice
