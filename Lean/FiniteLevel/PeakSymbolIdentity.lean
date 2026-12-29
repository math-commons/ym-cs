import PeakSymbolOrient
/-!
# Exact equality of the linearized covariant force with the Schur response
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
theorem schur_identity (C : Schur.Cov M) (F : Axis → Lattice.Uniform M) :
    actionForce C F = -current 1 1 (plaquetteMap C (rawCurl 1 F)) := by
  funext i
  rw [decompose,Pi.neg_apply,current_cyclic,fieldFace_at,fieldFace_at,Fin.sum_univ_three]
  fin_cases i
  · change deltaStar 0 (fieldFace C F 0 0) + deltaStar 1 (fieldFace C F 1 0) + deltaStar 2 (fieldFace C F 2 0) =
      -(deltaStar 1 (fieldFace C F 0 1) - deltaStar 2 (fieldFace C F 2 0))
    rw [fieldFace_zero,fieldFace_swap C F 1 0]
    abel
  · change deltaStar 0 (fieldFace C F 0 1) + deltaStar 1 (fieldFace C F 1 1) + deltaStar 2 (fieldFace C F 2 1) =
      -(deltaStar 2 (fieldFace C F 1 2) - deltaStar 0 (fieldFace C F 0 1))
    rw [fieldFace_zero,fieldFace_swap C F 2 1]
    abel
  · change deltaStar 0 (fieldFace C F 0 2) + deltaStar 1 (fieldFace C F 1 2) + deltaStar 2 (fieldFace C F 2 2) =
      -(deltaStar 0 (fieldFace C F 2 0) - deltaStar 1 (fieldFace C F 1 2))
    rw [fieldFace_zero,fieldFace_swap C F 0 2]
    abel

theorem action_at (C : Schur.Cov M) (F : Axis → Lattice.Uniform M) (i : Axis) (x : Site M) :
    actionForce C F i x = ∑ j, ∑ y, (Schur.Window.kernel C (y-x) i j).re • F j y := by
  simp only [actionForce,Finset.sum_apply,waveMap_at,Schur.Window.kernel]

#print axioms schur_identity
#print axioms action_at

end YMCS.Peak.Lattice
