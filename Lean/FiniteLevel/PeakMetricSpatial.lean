import PeakMetricDecay
/-!
# Exponential decay of the plaquette kernel in the periodic distance, following SpatialForce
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

open YMCS.Torus.Schur (Cov Orbit)
open Real
theorem spatial_plaquette (ht : 0 < τ) :
    ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧
    ∀ {M : Shape} {β : ℝ} {C : Cov M}, Orbit τ M β C →
    ∀ (x y : Site M) (i j : Axis),
      ‖plaquetteKernel C (y-x) i j‖ ≤ D * exp (-γ * dist (locate y) (locate x)) := by
  obtain ⟨s,B,h,b,t⟩ := plaquetteKernel_axis ht
  have a : 0 < log 2 := log_pos (by norm_num)
  refine ⟨s/(2*π)*log 2/3,2*B,by positivity,by positivity,?_⟩
  intro N y C o u v i j
  obtain ⟨k,g⟩ := max_side u v
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (t o (v-u) i j k)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply exp_le_exp.mpr
  have e := mul_le_mul_of_nonneg_left g (show 0 ≤ s/(2*π)*log 2/3 by positivity)
  exact e.trans_eq (by ring)

#print axioms spatial_plaquette

end YMCS.Peak.Lattice
