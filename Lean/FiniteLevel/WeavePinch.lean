import WeaveWheel
/-!
# Positive block domination gives a contractive factor at an invertible pivot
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


def Covers (T A : Mat I) : Prop :=
  ∀ U V : Mat I, Uᴴ * A * V + (Uᴴ * A * V)ᴴ ≤ Uᴴ * T * U + Vᴴ * T * V

lemma auxSquare {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (X : R) (a : star X * X ≤ 1) : ‖X‖ ≤ 1 := by
  have h : ‖star X * X‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg X)).mpr a
  rw [CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg X]

lemma norm_of_square (a : Aᴴ * A ≤ 1) : ‖A‖ ≤ 1 :=
  by
    rw [cstar_norm_def]
    apply auxSquare
    let f := toEuclideanCLM (n:=I) (𝕜:=ℂ)
    have h : 0 ≤ f (1 - star A * A) := by
      obtain ⟨Y,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr a)
      change 0 ≤ f (1 - Aᴴ * A)
      rw [e,map_mul,map_star]
      exact star_mul_self_nonneg _
    rw [map_sub,map_mul,map_star,map_one,sub_nonneg] at h
    exact h

lemma Covers.unit (a : Covers 1 A) : ‖A‖ ≤ 1 := by
  apply norm_of_square
  have h := a A 1
  rw [Matrix.mul_one,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_one,
    conjTranspose_one,Matrix.mul_one,Matrix.mul_one] at h
  exact le_of_add_le_add_left h

lemma Covers.scale {T S : Mat I} (h : Covers T A)
    (s : Sᴴ * T * S = 1) : Covers 1 (Sᴴ * A * S) := by
  intro U V
  have r := h (S*U) (S*V)
  conv_rhs => rw [← s]
  simpa only [conjTranspose_mul,Matrix.mul_assoc] using r

lemma Covers.split {T : Mat I} (h : Covers T A) (p : T.PosDef) :
    ∃ V : Mat I, ‖V‖ ≤ 1 ∧ A = CFC.sqrt T * V * CFC.sqrt T := by
  have q := nonneg_iff_posSemidef.mpr p.posSemidef
  let S := CFC.sqrt T
  have e : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)).isHermitian
  have d := (isUnit_iff_isUnit_det S).mp ((CFC.isUnit_sqrt_iff T q).mpr p.isUnit)
  have t : S⁻¹ᴴ * T * S⁻¹ = 1 := by
    have a : S*S = T := CFC.sqrt_mul_sqrt_self T q
    rw [conjTranspose_nonsing_inv,e,← a,← Matrix.mul_assoc,nonsing_inv_mul _ d,
      Matrix.one_mul,mul_nonsing_inv _ d]
  refine ⟨_,(h.scale t).unit,?_⟩
  change A = S * (S⁻¹ᴴ * A * S⁻¹) * S
  rw [conjTranspose_nonsing_inv,e,← Matrix.mul_assoc,← Matrix.mul_assoc,
    mul_nonsing_inv _ d,Matrix.one_mul,Matrix.mul_assoc,nonsing_inv_mul _ d,Matrix.mul_one]

#print axioms Covers.split

end Interlace
end YMCS.Torus.WilsonLoop.Time
