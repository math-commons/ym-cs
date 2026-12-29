import ContourTransition
import ContourMoment
/-!
# Using guarded real transitions and smoothing to obtain the depth comparison
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Real YMCS.Marked.FiniteLevel.Depth
variable {N i d : ℕ} {D : Data} {α : ℕ → ℝ} {C : ℝ}

variable {A : ℕ → ℝ → ℝ} {r δ s : ℝ}

structure Route (D : Data) (N d : ℕ) (C : ℝ) (α : ℕ → ℝ) (A : ℕ → ℝ → ℝ)
    (r δ s : ℝ) : Prop where
  ret : Return A D.T N d r δ s
  delay : 1 ≤ d
  back : ∀ i, i < N → D.back i = i+1-d
  matchM : ∀ i, i ≤ N → D.M i = A i r
  pos : ∀ i, i ≤ N → 0 ≤ D.M i
  peak : ∀ i, i < N → 0 ≤ D.h i ∧ D.h i ≤ exp (-8*C*α i)
  step : ∀ i, i < N → ∃ f : Fiber, f.Control ∧ D.T (i+1) = f.signed ∧
    Transition D i f ∧ f.θ*f.V ≤ α (i+1)/2
  one : 1 ≤ C
  large : ∀ i, i ≤ N → 4 ≤ α i
  cool : ∀ i, i < N → 2*α (i+1) ≤ α i
  window : ∀ i, i < N → α (i+1-d) ≤ C * α (i+1)
  initial : ‖D.original-D.Z 0‖ ≤ exp (-4*C*α 0) * D.T 0

variable (h : Route D N d C α A r δ s)
include h

theorem Route.chain : Chain D N C α := by
  refine ⟨h.ret.pos,h.pos,?_,?_,?_,h.peak,?_,?_,h.one,h.large,h.cool,?_,h.initial⟩
  · rw [h.matchM 0 (Nat.zero_le _)]
    exact h.ret.bare _ h.ret.nn le_rfl
  · intro i hi
    rw [h.back i hi]
    have := h.delay
    omega
  · intro i hi
    rw [h.matchM _ hi, h.back i hi]
    exact h.ret.delay hi
  · intro i hi
    obtain ⟨f,x,y,z,w⟩ := h.step i hi
    exact ⟨f,x,y,z.bounds.2,w⟩
  · intro i hi
    obtain ⟨f,_,_,z,_⟩ := h.step i hi
    exact z.bounds.1
  intro i hi
  rw [h.back i hi]
  exact h.window i hi

theorem Route.comparison
    (price : D.T N ≤ exp (2*C*α N) * ‖D.Z N‖) (nz : D.Z N ≠ 0) :
    |log ‖D.original‖ - log ‖D.Z N‖| ≤ 2 * exp (-2*C*α N) :=
  h.chain.logarithm price nz

#print axioms Route.chain
#print axioms Route.comparison

end YMCS.Contour
