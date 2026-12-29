import PeakSymbolDecompose
/-!
# Cyclic plaquette orientation and the vacuum backward curl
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

open YMCS.FourierMinimum
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
open YMCS.Torus.Schur.Window
open YMCS.Ward.Path
open scoped ComplexConjugate
variable {C : Schur.Cov M} {β τ : ℝ} {p : Mode M} {ζ : ℂ}

variable {φ ψ : Mode M → ℂ} {v₀ w₀ : Lattice.Uniform M}
lemma current_cyclic (F : Axis → Lattice.Uniform M) (i : Axis) :
    current 1 1 F i = deltaStar (i+1) (F (i+2)) - deltaStar (i+2) (F (i+1)) := by
  change current (blank M) 1 F i = _
  funext x
  simp only [current,Shift.curl,backwards,Shift.D,inv_one,one_smul,blank_back]
  rfl

def fieldFace (C : Schur.Cov M) (F : Axis → Lattice.Uniform M) (i j : Axis) :=
  faceMap C i j (delta i (F j) - delta j (F i))

lemma fieldFace_zero (C : Schur.Cov M) (F : Axis → Lattice.Uniform M) (i : Axis) :
    deltaStar i (fieldFace C F i i) = 0 := by
  funext x
  simp [deltaStar,jump,fieldFace,faceMap,waveMap_at]

lemma opposite (C : Schur.Cov M) (i j : Axis) : faceMap C i j = faceMap C j i := by
  unfold faceMap
  congr 1
  funext p
  simp only [multiplier,FourierMinimum.face,mul_comm]

lemma fieldFace_swap (C : Schur.Cov M) (F : Axis → Lattice.Uniform M) (i j : Axis) :
    deltaStar i (fieldFace C F i j) = -deltaStar i (fieldFace C F j i) := by
  rw [fieldFace,fieldFace,opposite C i j]
  funext x
  simp only [faceMap,wave_diff,deltaStar,jump,Pi.sub_apply,Pi.neg_apply]
  abel

lemma fieldFace_at (C : Schur.Cov M) (F : Axis → Lattice.Uniform M) (i : Axis) :
    plaquetteMap C (rawCurl 1 F) i = fieldFace C F (i+1) (i+2) := by
  change convolve _ (rawCurl 1 F i) = _
  rw [raw_cyclic]
  rfl

#print axioms current_cyclic
#print axioms fieldFace_swap
#print axioms fieldFace_at

end YMCS.Peak.Lattice
