import MirrorPrice
/-!
# A positive squared-modulus integral controls the signed partition from below
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

def positive (N : Shape) (β : ℝ) (k : ℤ) := ∫ U : Field N, paired β k U ∂prior N

lemma paired_eq (β : ℝ) (k : ℤ) (U : Field N) :
    (paired β k U : ℂ) = density β k U * conj (determinant k U) := by
  rw [paired,density,mul_assoc,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]

lemma integral_eq (N : Shape) (β : ℝ) (k : ℤ) :
    (positive N β k:ℂ) =
      ∫ U : Field N, density β k U * conj (determinant k U) ∂prior N := by
  rw [positive,← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun U => paired_eq _ _ U)

theorem positive_le (d : EvenBox N) (β : ℝ) (k : ℤ) :
    positive N β k ≤ ‖Z N β k‖ * price N k := by
  have h := ((determinant_size N k).star.cost _ _ (probe_density d β k)).read
  rw [← integral_eq,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

#print axioms paired_eq
#print axioms integral_eq
#print axioms positive_le

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
