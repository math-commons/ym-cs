import PeakSymbolColors
/-!
# The vacuum angular Hessian equals the matched plaquette form, with its full stiffness factor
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
lemma paired_links (F E : Axis → Lattice.Uniform M) :
    pairing 1 F E = ∑ e : Site M × Axis, ⟪F e.2 e.1,E e.2 e.1⟫ := by
  rw [pairing_sum zero_lt_one,one_pow,one_mul,Fintype.sum_prod_type,sum_comm]

theorem angular_force (hc : Schur.Positive C) (hb : 0 < β) (v : Space M) :
    Vacuum.form β C (vel v) = β * pairing 1 (actionForce C (colors v)) (colors v) := by
  rw [paired_links,mul_sum,Vacuum.form]
  simp_rw [Schur.Window.Density.position hc hb]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm,force_link,mul_sum]
  exact sum_congr rfl fun f _ => link_colors v e.1 f.1 e.2 f.2 _

theorem angular_form (hc : Schur.Positive C) (hb : 0 < β) (v : Space M) :
    Vacuum.form β C (vel v) =
      β * Lattice.form (plaquetteMap C) 1 (rawCurl 1 (colors v)) (rawCurl 1 (colors v)) := by
  rw [angular_force hc hb,schur_identity,Lattice.form,parts]
  simp only [pairing,pair,Pi.neg_apply,map_neg,inner_neg_left,sum_neg_distrib]

#print axioms angular_force
#print axioms angular_form

end YMCS.Peak.Lattice
