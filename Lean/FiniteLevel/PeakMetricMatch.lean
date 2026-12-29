import PeakMetricConvolve
/-!
# A matched symmetric operator for every Schur history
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

theorem plaquette_symm (C : Schur.Cov M) : SymmetricForm (plaquetteMap C) 1 := by
  intro D F
  simp only [form,pairing_sum zero_lt_one,one_pow,one_mul]
  refine sum_congr rfl fun i _ => ?_
  change (∑ x, ⟪convolve (rowWeight C i) (D i) x,F i x⟫) =
    ∑ x, ⟪convolve (rowWeight C i) (F i) x,D i x⟫
  simp only [convolve_at,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← neg_sub _ _,row_even,real_inner_comm]

theorem matched_metric (ht : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M}, Schur.Orbit τ M β C →
      SymmetricForm (plaquetteMap C) 1 ∧ Matched (plaquetteMap C) (plaquettePaths C) K := by
  obtain ⟨K,hk,z⟩ := path_price ht
  exact ⟨K,hk,fun {_ _ C} o => ⟨plaquette_symm C,z o,plaquette_reads C⟩⟩

#print axioms plaquette_symm
#print axioms matched_metric

end YMCS.Peak.Lattice
