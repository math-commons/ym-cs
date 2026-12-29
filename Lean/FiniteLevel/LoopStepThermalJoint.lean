import LoopStepThermalMarked
/-!
# Two real restrictions on a common signed joint space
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


variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- A common marked test on the joint space, with the input and output
cuts realized by the two densities. Only their difference pays variation. -/
def Joint (B ε : ℝ) (v w : G) : Prop :=
  0 ≤ B ∧ ∃ (X : Type) (_m : MeasurableSpace X) (μ : Measure X)
    (f : X → G) (p q : X → ℂ),
      Integrable p μ ∧ Integrable q μ ∧
      Integrable (fun x => p x • f x) μ ∧ Integrable (fun x => q x • f x) μ ∧
      (∀ᵐ x ∂μ, ‖f x‖ ≤ B) ∧ (∫ x, ‖p x - q x‖ ∂μ) ≤ ε ∧
      (∫ x, p x • f x ∂μ) = v ∧ (∫ x, q x • f x ∂μ) = w

theorem Joint.diff {B ε : ℝ} {v w : G} (h : Joint B ε v w) : ‖v-w‖ ≤ B * ε := by
  obtain ⟨z,X,m,μ,f,p,q,i,k,r,s,h,c,rfl,rfl⟩ := h
  rw [← integral_sub r s]
  apply le_trans _ (mul_le_mul_of_nonneg_left c z)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((i.sub k).norm.const_mul B)
  filter_upwards [h] with x b
  change ‖p x • f x - q x • f x‖ ≤ B * ‖p x - q x‖
  rw [← sub_smul,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

namespace Witness

variable (w : Witness D n a C)
include w

theorem joint {F : ℕ → G} {F₀ : G}
    {L R : ℝ} (v : j ≤ n) (b : L ≤ C*a j) (f : R ≤ C*a j)
    (start : Joint (exp L * exp (R * (j:ℝ))) (exp (-4*C*a 0) * D.T 0) F₀ (F 0))
    (between : ∀ i, i < j → Joint (exp L * exp (R * (j-i:ℕ)))
        (D.h i * D.M i) (F i) (F (i+1))) :
    ‖D.original⁻¹ • F₀ - D.original⁻¹ • F j‖ ≤ 2 * exp (-C*a j) :=
  w.marked v b f start.diff fun i h => (between i h).diff

end Witness
end Thermal

end Step

#print axioms Step.Thermal.Joint.diff
#print axioms Step.Thermal.Witness.joint

end YMCS.Torus.WilsonLoop.Time
