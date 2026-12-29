import LoopStepSeamColor
/-!
# One open stretch of a shared side converges in operator norm to the alternating projector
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

namespace Bundle
open scoped Kronecker Matrix.Norms.L2Operator

abbrev Layer := Block × ℝ

def joint (v : Layer) : Mat := v.1 ⊗ₖ v.1
def frame (v : Layer) : Mat := joint v * gate v.2

lemma collapse (L : List Layer) :
    (L.map frame).prod = (L.map joint).prod * gate (L.map Prod.snd).sum := by
  induction L with
  | nil => simp [gate_zero]
  | cons v L ih =>
    have e : gate v.2 * (L.map joint).prod = (L.map joint).prod * gate v.2 := by
      clear ih
      induction L with
      | nil => simp
      | cons w L g =>
        rw [List.map_cons,List.prod_cons,← Matrix.mul_assoc,
          show gate v.2 * joint w = joint w * gate v.2 from prop_column _ _,
          Matrix.mul_assoc,g,Matrix.mul_assoc]
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,frame,gate_add]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (gate _),e]
    simp only [Matrix.mul_assoc]

lemma unit_alt {L : List Layer} (e : ∀ v ∈ L, v.1.det = 1) :
    (L.map joint).prod * alt = alt := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [List.map_cons,List.prod_cons,Matrix.mul_assoc,ih (fun w h => e w (by simp [h])),
      joint,alt_diagonal,e v (by simp),one_smul]

theorem stretch {L : List Layer} (e : ∀ v ∈ L, v.1.det = 1) (c : ‖(L.map joint).prod‖ ≤ 1) :
    ‖(L.map frame).prod - alt‖ ≤ Real.exp (-4*(L.map Prod.snd).sum) := by
  rw [collapse,gate,prop,mul_add,unit_alt e,add_sub_cancel_left,Matrix.mul_smul,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    ((norm_mul_le ..).trans (mul_le_one₀ c (norm_nonneg _) sym_norm))

end Bundle

end Step

#print axioms Step.Bundle.collapse
#print axioms Step.Bundle.unit_alt
#print axioms Step.Bundle.stretch

end YMCS.Torus.WilsonLoop.Time
