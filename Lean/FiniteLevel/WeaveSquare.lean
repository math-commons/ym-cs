import WeaveEstimate
/-!
# Operator contractions are characterized by positivity of the defect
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


lemma auxDefect {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (X : R) (a : ‖X‖ ≤ 1) : ∃ Y, 1 - star X * X = star Y * Y := by
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
  rw [sub_nonneg,← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg X),
    CStarRing.norm_star_mul_self]
  exact mul_le_one₀ a (norm_nonneg _) a

lemma defect (a : ‖A‖ ≤ 1) : (1 - Aᴴ * A).PosSemidef := by
  rw [← nonneg_iff_posSemidef]
  let f := toEuclideanCLM (n:=I) (𝕜:=ℂ)
  obtain ⟨Y,e⟩ := auxDefect (f A) a
  obtain ⟨B,rfl⟩ := f.surjective Y
  have b : 1 - star A * A = star B * B := by
    refine f.injective (show f (1-star A * A) = f (star B * B) from ?_)
    rw [map_sub,map_one,map_mul,map_star,map_mul,map_star]
    exact e
  change 0 ≤ 1 - star A * A
  rw [b]
  exact star_mul_self_nonneg _

#print axioms defect

end Interlace
end YMCS.Torus.WilsonLoop.Time
