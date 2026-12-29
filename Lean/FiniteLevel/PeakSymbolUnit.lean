import PeakSymbolEnergy
/-!
# The bare Wilson covariance gives the exact identity on plaquettes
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
lemma unit_weight (x : Site M) (i : Axis) : rowWeight (Schur.wilson M) i x =
    if x = 0 then 1 else 0 := by
  have v (p : Mode M) : multiplier (Schur.wilson M) p (i+1) (i+2) = 1 := by
    by_cases e : p = 0
    · rw [multiplier,if_pos e]
    rw [multiplier,if_neg e]
    exact Schur.wilson_face e _ _
  simp only [rowWeight,plaquetteKernel,rowCoef,v,Complex.ofReal_one,mul_one]
  rw [AddChar.sum_apply_eq_ite]
  by_cases e : x = 0
  · rw [e,neg_zero,if_pos rfl,if_pos rfl,div_self (Cells.nzVolume M),Complex.one_re]
  simp [e]

theorem plaquette_id (F : Axis → Lattice.Uniform M) :
    plaquetteMap (Schur.wilson M) F = F := by
  funext i x
  change convolve _ _ _ = _
  rw [convolve_at]
  simp [unit_weight,sub_eq_zero,ite_smul]

theorem angular_identity (v : Space M) :
    Vacuum.form 1 (Schur.wilson M) (vel v) =
      pairing 1 (rawCurl 1 (colors v)) (rawCurl 1 (colors v)) := by
  rw [angular_form (Schur.wilson_pos M) zero_lt_one,one_mul,Lattice.form,plaquette_id]

#print axioms unit_weight
#print axioms plaquette_id
#print axioms angular_identity

end YMCS.Peak.Lattice
