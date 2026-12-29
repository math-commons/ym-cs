import PeakWideAll
/-!
# Gauge covariance of forward and backward shifts on color fields
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
def gaugeVec (γ : Frames M) : Lattice.Uniform M →ₗ[ℝ] Lattice.Uniform M where
  toFun v x := Colour.adjoint (γ x) (v x)
  map_add' v w := by funext x; exact map_add (Colour.adjoint _) _ _
  map_smul' a v := by funext x; exact map_smul (Colour.adjoint _) _ _

lemma gaugeVec_at (γ : Frames M) (v : Lattice.Uniform M) (x : Site M) :
    gaugeVec γ v x = Colour.adjoint (γ x) (v x) := rfl

lemma gauge_direct (γ : Frames M) (U : Field M) (i : Axis) (v : Lattice.Uniform M) :
    direct (rotate γ U) i (gaugeVec γ v) = gaugeVec γ (direct U i v) := by
  funext x
  rw [direct_at,gaugeVec_at,gaugeVec_at,direct_at,← adj_mul,← adj_mul,rotate,
    mul_assoc,inv_mul_cancel,mul_one]

lemma gauge_back (γ : Frames M) (U : Field M) (i : Axis) (v : Lattice.Uniform M) :
    (direct (rotate γ U) i).symm (gaugeVec γ v) = gaugeVec γ ((direct U i).symm v) := by
  apply (direct (rotate γ U) i).injective
  rw [LinearIsometryEquiv.apply_symm_apply,gauge_direct,LinearIsometryEquiv.apply_symm_apply]

#print axioms gauge_direct
#print axioms gauge_back

end YMCS.Peak.Lattice
