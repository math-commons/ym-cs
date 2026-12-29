import ContourFiber
import CompactCalibration
/-!
# From compact fiber bounds to a comparison independent of the ultraviolet depth
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open Real YMCS.Marked.FiniteLevel.Depth
variable {N i : ℕ} {D : Data} {α : ℕ → ℝ} {C : ℝ}

/-- f and its integration spaces can change at every single step.
The delay is a support statement for nested real restrictions. -/
structure Chain (D : Data) (N : ℕ) (C : ℝ) (α : ℕ → ℝ) : Prop where
  t : ∀ i, i ≤ N → 0 ≤ D.T i
  m : ∀ i, i ≤ N → 0 ≤ D.M i
  start : D.M 0 ≤ 2*D.T 0
  prev : ∀ i, i < N → D.back i ≤ i
  support : ∀ i, i < N → D.M (i+1) ≤ 2*D.T (D.back i)
  peak : ∀ i, i < N → 0 ≤ D.h i ∧ D.h i ≤ exp (-8*C*α i)
  local_step : ∀ i, i < N → ∃ f : Fiber, f.Control ∧ D.T (i+1) = f.signed ∧
    D.T i ≤ f.positive + D.h i * D.M i ∧ f.θ*f.V ≤ α (i+1)/2
  signed_step : ∀ i, i < N → ‖D.Z i - D.Z (i+1)‖ ≤ D.h i * D.M i
  one : 1 ≤ C
  large : ∀ i, i ≤ N → 4 ≤ α i
  cool : ∀ i, i < N → 2*α (i+1) ≤ α i
  window : ∀ i, i < N → α (D.back i) ≤ C * α (i+1)
  initial : ‖D.original-D.Z 0‖ ≤ exp (-4*C*α 0) * D.T 0

def direct (D : Data) (α : ℕ → ℝ) : Data :=
  {D with P := fun i => exp (α (i+1)/2), err := fun _ => 0}

theorem Chain.real (h : Chain D N C α) : Local (direct D α) N := by
  refine ⟨h.t,h.m,h.start,h.prev,fun i hi => ⟨(h.peak i hi).1,le_rfl⟩,?_,?_,?_⟩
  · intro j v
    obtain ⟨f,p,s,t,u⟩ := h.local_step j v
    apply t.trans
    refine add_le_add_left (p.price.trans ?_) _
    change _ ≤ exp (α (j+1)/2)*D.T (j+1)
    rw [← s]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr u) (h.t _ v)
  · intro j v
    exact (h.signed_step j v).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (h.m _ v)) (h.peak _ v).1)
  · intro j v
    simpa [direct] using h.support j v

lemma Chain.margins (h : Chain D N C α) : Margins (direct D α) N C α :=
  ⟨h.one,h.large,h.cool,h.window,fun _ _ => le_rfl,
    fun j v => (h.peak j v).2,fun _ _ => (exp_pos _).le⟩

theorem Chain.absolute (h : Chain D N C α) :
    ‖D.original-D.Z N‖ ≤ D.T N / exp (4*C*α N) := by
  apply terminal (D := direct D α) h.real (make_budget h.margins)
  apply (mul_le_mul_of_nonneg_right h.initial (exp_pos (4*C*α 0)).le).trans
  rw [mul_right_comm, ← exp_add, show -4*C*α 0 + 4*C*α 0 = 0 by ring, exp_zero, one_mul]
  exact le_rfl

theorem Chain.logarithm (h : Chain D N C α)
    (price : D.T N ≤ exp (2*C*α N) * ‖D.Z N‖) (nz : D.Z N ≠ 0) :
    |log ‖D.original‖ - log ‖D.Z N‖| ≤ 2 * exp (-2*C*α N) :=
  log_margin (D := direct D α) h.real h.margins h.initial price nz

#print axioms Chain.real
#print axioms Chain.absolute
#print axioms Chain.logarithm

end YMCS.Contour
