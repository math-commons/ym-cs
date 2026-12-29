import LoopGeometry
/-!
# Wilson insertions on the regulated field space and bounded signed integrals
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

namespace Contour

variable (C D : Contour N)

def multiplier : Insertion (Field N) := ⟨C.value,C.continuous.measurable,C.bound,C.real⟩

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def operator : Lp E 2 (prior N) →L[ℂ] Lp E 2 (prior N) :=
  C.multiplier.operator E (prior N)

theorem action (f : Lp E 2 (prior N)) :
    ∀ᵐ U ∂prior N, C.operator E f U = C.value U • f U :=
  C.multiplier.apply_ae E _ f

theorem contraction : ‖C.operator E‖ ≤ 1 := C.multiplier.norm_le E _

theorem symmetric [CompleteSpace E] : IsSelfAdjoint (C.operator E) :=
  C.multiplier.selfadjoint E _

theorem commutes : Commute (C.operator E) (D.operator E) :=
  C.multiplier.commute E D.multiplier _

end Contour

variable {n : ℕ}

def correlator (β : ℝ) (k : ℤ) (C : Fin n → Contour N) : ℂ :=
  expectation β k (fun U => ∏ j, (C j).value U)

lemma integrable (β : ℝ) (k : ℤ) (C : Fin n → Contour N) :
    Integrable (fun U => density β k U * ∏ j, (C j).value U) (prior N) :=
  ((density_continuous β k).mul (continuous_finsetProd _ fun j _ =>
    (C j).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma product_bound (C : Fin n → Contour N) (U : Field N) : ‖∏ j, (C j).value U‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => (C j).bound U)

theorem variation_bound (β : ℝ) (k : ℤ) (C : Fin n → Contour N) :
    ‖correlator β k C‖ ≤ (∫ U, ‖density β k U‖ ∂prior N) / ‖Z N β k‖ := by
  rw [correlator,expectation,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le (density_integrable β k).norm
  filter_upwards with U
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (product_bound C U)

#print axioms Contour.action
#print axioms Contour.contraction
#print axioms Contour.symmetric
#print axioms Contour.commutes
#print axioms integrable
#print axioms product_bound
#print axioms variation_bound

end YMCS.Torus.WilsonLoop
