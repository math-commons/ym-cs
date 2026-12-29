import PeakMetricPrices
/-!
# The rows are even and have exact mass one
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

theorem row_even (C : Schur.Cov M) (i : Axis) (x : Site M) :
    rowWeight C i (-x) = rowWeight C i x := by
  have e : conj (plaquetteKernel C (-x) (i+1) (i+2)) = plaquetteKernel C x (i+1) (i+2) := by
    simp only [plaquetteKernel,rowCoef,neg_neg,map_div₀,map_natCast,map_sum,map_mul,
      Cells.inv_char,Complex.conj_ofReal]
  exact (Complex.conj_re _).symm.trans (congrArg Complex.re e)

theorem row_total (f : Mode M → ℂ) : ∑ x, rowCoef x f = f 0 := by
  simp only [rowCoef,← sum_div]
  rw [sum_comm]
  have a (q : Mode M) : ∑ x, q (-x) = ∑ x, q x :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  simp only [← sum_mul,a,AddChar.sum_eq_ite,ite_mul,zero_mul,sum_ite_eq',mem_univ,
    if_true]
  exact mul_div_cancel_left₀ _ (Cells.nzVolume M)

theorem row_one (C : Schur.Cov M) (i : Axis) : ∑ x, rowWeight C i x = 1 := by
  simp only [rowWeight,plaquetteKernel,← Complex.re_sum,row_total,multiplier,if_true,
    Complex.ofReal_re]

#print axioms row_even
#print axioms row_one

end YMCS.Peak.Lattice
