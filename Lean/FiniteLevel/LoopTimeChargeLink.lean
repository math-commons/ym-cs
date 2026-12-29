import LoopTimeChargeRaw
/-!
# One transfer link under a transported fermionic twist
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {X G : Type} [Group G] [TopologicalSpace G] [DecidableEq I]
    {act : G → X → X} {K : X → X → ℂ}
    {φ : I → X → ℂ} {ρ : G → Mat J}

lemma raw_step (q : Rotation G J ρ)
    (m : ∀ a b x, act (a*b) x = act a (act b x))
    (s : ∀ a y x, K (act a y) (act a x) = K y x)
    (d : ∀ x y, K x y = ∑ i, conj (φ i x) * φ i y)
    (r a b : G) (x y : X) :
    (raw act φ ρ (y,b))ᴴ * repeatMat I (ρ r⁻¹) * raw act φ ρ (x,a) =
      K y (act (a⁻¹*b)⁻¹ x) • ρ (a⁻¹*(r*b))⁻¹ := by
  have k := s b y (act (a⁻¹*b)⁻¹ x)
  rw [← m,_root_.mul_inv_rev,inv_inv,mul_inv_cancel_left] at k
  rw [Matrix.mul_assoc,raw,raw,repeat_slice,adj_slice,← d,← Matrix.mul_assoc,
    between_rep q]
  rw [k,_root_.mul_inv_rev a⁻¹ b,inv_inv]

end Charge

#print axioms Charge.raw_step

end YMCS.Torus.WilsonLoop.Time
