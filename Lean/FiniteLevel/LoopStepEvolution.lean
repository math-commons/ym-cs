import LoopStepReflected
/-!
# Backward stability of the Wilson deformation equation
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : ℝ → E} {P : ℝ → ℝ} {ε : ℝ}

/-- Cumulative gain, not the instantaneous coefficient. -/
structure Evolution (Y : ℝ → E) (P : ℝ → ℝ) (ε : ℝ) : Prop where
  start : P 0 = 0
  gain : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ P t
  drift : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ (p : ℝ) (y : E),
    HasDerivAt P p t ∧ HasDerivAt Y y t ∧ ‖y - p • Y t‖ ≤ ε

lemma damped_derivative {p t : ℝ} {y : E} (d : HasDerivAt P p t)
    (g : HasDerivAt Y y t) :
    HasDerivAt (fun s => Real.exp (-(P s)) • Y s)
      (Real.exp (-(P t)) • (y - p • Y t)) t := by
  rw [smul_sub, ← mul_smul, sub_eq_add_neg, ← neg_smul, ← mul_neg]
  exact d.neg.exp.smul g

theorem Evolution.integrate (h : Evolution Y P ε) :
    ‖Real.exp (-(P 1)) • Y 1 - Y 0‖ ≤ ε := by
  let Z : ℝ → E := fun t => Real.exp (-(P t)) • Y t
  have d (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      DifferentiableAt ℝ Z x ∧ ‖deriv Z x‖ ≤ ε := by
    obtain ⟨p,y,a,b,q⟩ := h.drift x hx
    have k := damped_derivative a b
    refine ⟨k.differentiableAt,?_⟩
    unfold Z
    rw [k.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.gain x hx)))).trans q
  have l := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (d x hx).1) (fun x hx => (d x hx).2)
    (convex_Icc (0:ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa [Z,h.start] using l

theorem Evolution.endpoint (h : Evolution Y P ε) (k : ‖Y 1‖ ≤ 1) :
    ‖Y 0‖ ≤ Real.exp (-(P 1)) + ε := by
  have r := h.integrate
  rw [norm_sub_rev] at r
  have m : ‖Real.exp (-(P 1)) • Y 1‖ ≤ Real.exp (-(P 1)) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le k
  exact (norm_le_norm_sub_add (Y 0) _).trans
    ((add_le_add r m).trans_eq (add_comm _ _))

end Step

#print axioms Step.damped_derivative
#print axioms Step.Evolution.integrate
#print axioms Step.Evolution.endpoint

end YMCS.Torus.WilsonLoop.Time
