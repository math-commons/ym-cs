import LoopTimeChargeSpun
/-!
# Independent gauge and determinant factors on a transported seam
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

variable {X G : Type} [Group G] [TopologicalSpace G] [DecidableEq I] [DecidableEq J]
    {act : G → X → X} {K : X → X → ℂ} {n : ℕ}
    {φ : I → X → ℂ} {ρ : G → Mat J}

def kernel (act : G → X → X) (K : X → X → ℂ)
    (x : Fin (n+1) → X) (v : Fin (n+1) → G) :=
  ∏ i, K (x (finRotate _ i)) (act (v i)⁻¹ (x i))

def spin (ρ : G → Mat J) (M : X → Mat J)
    (x : Fin (n+1) → X) (v : Fin (n+1) → G) :=
  trace (Bridge.product (fun i => ρ (v i)⁻¹ * M (x i)))

omit [DecidableEq J] in
lemma spun_raw (q : Rotation G J ρ)
    (m : ∀ a b x, act (a*b) x = act a (act b x))
    (s : ∀ a y x, K (act a y) (act a x) = K y x)
    (d : ∀ x y, K x y = ∑ i, conj (φ i x) * φ i y)
    (M : X → Mat J) (r : G) (x : Fin (n+1) → X) (h : Fin (n+1) → G) (g : G) :
    spun (raw act φ ρ) (repeatMat I (ρ r⁻¹)) x h g M =
      kernel act K x (between h g) * spin ρ M x (twist r h (between h g)) := by
  unfold spun
  simp_rw [← Matrix.mul_assoc _ (raw act φ ρ _) _,raw_step q m s d,updated,
    inv_mul_cancel_left,smul_mul_assoc]
  rw [product_smul,trace_smul]
  rfl

end Charge

#print axioms Charge.spun_raw

end YMCS.Torus.WilsonLoop.Time
