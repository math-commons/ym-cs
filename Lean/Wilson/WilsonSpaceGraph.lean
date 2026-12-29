import WilsonSpaceVector
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Calculus
/-!
# The strong infinitesimal generator with U(t) = exp(i t H)
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

variable [CompleteSpace E]

open scoped Interval
variable {x y a b : E}


def graphAt (u : Represents W g c φ) (x y : E) :=
  HasDerivAt (fun t : ℝ => u.evolution t x) (Complex.I • y) 0

def differential (u : Represents W g c φ) : Submodule ℂ (E × E) where
  carrier := {p | graphAt u p.1 p.2}
  zero_mem' := by
    change graphAt u 0 0
    simp [graphAt]
    exact hasDerivAt_const _ _
  add_mem' := by
    rintro ⟨x,y⟩ ⟨a,b⟩ (p : graphAt u x y) (q : graphAt u a b)
    change graphAt u (x+a) (y+b)
    simp only [graphAt,map_add,smul_add]
    exact HasDerivAt.add p q
  smul_mem' := by
    rintro α ⟨x,y⟩ (p : graphAt u x y)
    change graphAt u (α • x) (α • y)
    simp only [graphAt,map_smul]
    rw [smul_comm Complex.I]
    exact HasDerivAt.const_smul α p

def generator (u : Represents W g c φ) : E →ₗ.[ℂ] E := (differential u).toLinearPMap

theorem generator_graph : (generator u).graph = differential u := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ h (rfl : x = 0)
  have k : graphAt u 0 y := h
  simp only [graphAt,map_zero] at k
  exact (smul_eq_zero.mp (k.unique (hasDerivAt_const _ _))).resolve_left Complex.I_ne_zero

theorem generator_iff (x y : E) :
    (x,y) ∈ (generator u).graph ↔ graphAt u x y := by rw [generator_graph]; rfl

theorem state_generator (p : ℕ) {z : ℂ} (h : z ∈ zone) :
    graphAt u (state φ p z) (deriv (state φ p) z) := by
  simpa [graphAt] using u.orbit_deriv p h 0

#print axioms differential
#print axioms generator
#print axioms generator_graph
#print axioms generator_iff
#print axioms state_generator
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
