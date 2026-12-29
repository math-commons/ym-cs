import PeakChordControl
/-!
# The physical pairing for an unscaled covariant increment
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

def raw (U : Field M) := dual U 1

def changeLink (U W : Field M) (i : Axis) (x : Site M) := W (x,i) * (U (x,i))⁻¹

def spin (U W : Field M) (i : Axis) : Uniform M := fun x => sine (changeLink U W i x)

def rawCurl (U : Field M) (F : Axis → Uniform M) (i : Axis) :=
  Shift.curl 1 (direct U) F (i+1) (i+2)

lemma raw_at (U : Field M) (i : Axis) (x : Site M) :
    raw U i x = sine (Torus.face U x (i+1) (i+2)) := by simp [raw,dual]

lemma direct_image (U : Field M) (h : ℝ) (i : Axis) (w : Uniform M) :
    physicalMap h (direct U i w) = transport U i (physicalMap h w) := by
  ext x
  rw [physical_at,direct_at,transport_at,physical_at,map_smul]

lemma reverse_image (U : Field M) (h : ℝ) (i : Axis) (w : Uniform M) :
    physicalMap h ((direct U i).symm w) = (transport U i).symm (physicalMap h w) := by
  apply (transport U i).injective
  rw [← direct_image,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

lemma raw_adjoint (U : Field M) (h : ℝ) (i : Axis) (w v : Uniform M) :
    pair h w (Shift.D 1 (direct U i) v) = pair h (Shift.D 1 (direct U i).symm w) v := by
  rw [pair,pair,Shift.D,Shift.D,inv_one,one_smul,one_smul,map_sub,map_sub,direct_image,reverse_image,
    inner_sub_right,inner_sub_left,Shift.adjoint,LinearIsometryEquiv.symm_symm]

#print axioms raw_at
#print axioms direct_image
#print axioms raw_adjoint

end YMCS.Peak.Lattice
