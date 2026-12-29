import BeamIdentity
/-!
# The two transfer spectra appear with squared matrix element weights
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


variable [DecidableEq I] {n : ℕ}
variable (A V H : Mat I) (p : Bool) (t : Aux.T n)

lemma diagonal (w : I → ℝ) (a b : ℕ) :
    pair (Matrix.diagonal (fun i => (w i:ℂ))) V Vᴴ a b =
    ∑ i, ∑ j, (↑(‖V i j‖ ^ 2 * w i ^ a * w j ^ b) : ℂ) := by
  rw [pair,diagonal_pow,diagonal_pow,trace]
  refine sum_congr rfl (fun i _ => ?_)
  rw [diag_apply,mul_apply]
  simp only [mul_diagonal,diagonal_mul,Pi.pow_apply]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [conjTranspose_apply,Complex.star_def,Complex.ofReal_mul,
    ← Complex.mul_conj',Complex.ofReal_pow]
  ring

lemma eigen {A : Mat I} (q : A.PosSemidef) :
    ∃ (w : I → ℝ) (D : Mat I), (∀ i, 0 ≤ w i) ∧
      ∀ a b : ℕ, pair A V Vᴴ a b =
        ∑ i, ∑ j, (↑(‖D i j‖ ^ 2 * w i ^ a * w j ^ b) : ℂ) := by
  let U := q.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ (Mat I) U
  let w := q.isHermitian.eigenvalues
  let R := Matrix.diagonal (fun i => (w i:ℂ))
  have g : A = e R := q.isHermitian.spectral_theorem
  refine ⟨w,e.symm V,q.eigenvalues_nonneg,fun a b => ?_⟩
  rw [← diagonal (e.symm V) w a b,pair,pair]
  have h (B : Mat I) : trace (e B) = trace B := by
    unfold e
    rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,U.property.1,Matrix.one_mul]
  conv_rhs => rw [← h]
  simp only [map_mul,map_pow,StarAlgEquiv.apply_symm_apply,← star_eq_conjTranspose,map_star]
  rw [g]

#print axioms diagonal
#print axioms eigen

end Beam
end YMCS.Torus.WilsonLoop.Time
