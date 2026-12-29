import LoopStepThermalJoint
import LoopStepNarrowFiber
/-!
# A full step of clearance pays both normalizations at a thermal stop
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

namespace Step
open Reference Vacuum.Forest

namespace Thermal
open YMCS.Marked.FiniteLevel.Depth YMCS.Contour Real
variable {D : YMCS.Marked.FiniteLevel.Depth.Data} {n i j : ℕ} {a : ℕ → ℝ} {C : ℝ}


open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {M : Shape} {I J : Laws M}
namespace Witness

variable (w : Witness D n a C)
include w


theorem sharp {G : Type*} [NormedAddCommGroup G] {F : ℕ → G} {F₀ : G}
    (v : i+1 ≤ n) (u : 32*a (i+1) ≤ a i)
    (start : ‖F₀ - F 0‖ ≤ exp (C*a 0) * (exp (-4*C*a 0) * D.T 0))
    (between : ∀ j, j < i+1 → ‖F j - F (j+1)‖ ≤ exp (C*a j) * (D.h j * D.M j)) :
    ‖F₀ - F (i+1)‖ ≤ 2 * exp (-(8*(3*C*a (i+1)))) * ‖D.original‖ := by
  have z := (between i (Nat.lt_succ_self i)).trans (w.cost v)
  have y := w.stop (by omega : i ≤ n) start fun j h => between j (by omega)
  have p : 2 * exp (-C*a i) ≤ exp (-(8*(3*C*a (i+1)))) := by
    have d : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_right d (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [w.margins.size (i:=i+1) v,
      mul_le_mul_of_nonneg_left u (zero_le_one.trans w.one)]
  apply (norm_sub_le_norm_sub_add_norm_sub F₀ (F i) _).trans
  linarith only [y,z,mul_le_mul_of_nonneg_right p (norm_nonneg D.original)]

theorem price_stop (v : i ≤ n) :
    D.T i / ‖D.original‖ ≤ exp (3*C*a i) := by
  rw [div_le_iff₀ (norm_pos_iff.mpr w.nonzero)]
  apply (w.variation v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp (C*a i) by
    linarith only [add_one_le_exp (C*a i),w.margins.size (i:=i) v]) (exp_pos _).le).trans
  rw [← exp_add,show C*a i + 2*C*a i = 3*C*a i by ring]

theorem receipt (v : i+1 ≤ n) (u : 32*a (i+1) ≤ a i)
    (tr : I.trace = D.original) (mass : J.mass = D.T (i+1))
    {F : ℕ → DensitySpace M} (last : F (i+1) = asDensity J)
    (start : ‖asDensity I - F 0‖ ≤ exp (C*a 0) * (exp (-4*C*a 0) * D.T 0))
    (between : ∀ j, j < i+1 → ‖F j - F (j+1)‖ ≤ exp (C*a j) * (D.h j * D.M j)) :
    CapBudget I J (3*C*a (i+1)) := by
  refine ⟨tr.symm ▸ w.nonzero,?_,?_⟩
  · rw [tr,mass]
    exact w.price_stop v
  · have e := w.sharp v u start between
    rw [last,← sub_density,density_mass] at e
    rw [tr,div_le_iff₀ (norm_pos_iff.mpr w.nonzero)]
    exact e

end Witness
end Thermal

end Step

#print axioms Step.Thermal.Witness.sharp
#print axioms Step.Thermal.Witness.price_stop
#print axioms Step.Thermal.Witness.receipt

end YMCS.Torus.WilsonLoop.Time
