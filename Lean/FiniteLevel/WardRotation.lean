import WardTorus
/-!
# Axis symmetry of the finite cubic Green function and missing constant mode
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
variable {L : ℕ+} (l : Fin 3)

def turn (L : ℕ+) (p : Equiv.Perm Axis) : Point L ≃+ Point L where
  toFun x i := x (p.symm i)
  invFun x i := x (p i)
  left_inv x := by funext i; change x (p.symm (p i)) = x i; rw [p.symm_apply_apply]
  right_inv x := by funext i; change x (p (p.symm i)) = x i; rw [p.apply_symm_apply]
  map_add' _ _ := rfl

lemma turn_axis (p : Equiv.Perm Axis) (i : Axis) :
    turn L p (stepVec L i) = stepVec L (p i) := by
  funext j
  change (Pi.single i 1 : Axis → ZMod L) (p.symm j) = (Pi.single (p i) 1 : Axis → ZMod L) j
  by_cases h : j = p i
  · simp [h]
  rw [Pi.single_eq_of_ne (fun e => h (p.symm_apply_eq.mp e)),Pi.single_eq_of_ne h]

theorem turn_green (p : Equiv.Perm Axis) (x : Point L) :
    propagator (turn L p x) = propagator x := by
  suffices (fun z => propagator (turn L p z)) = propagator from congrFun this x
  apply green_unique
  · intro z
    have e := laplace_green (turn L p z)
    rw [laplace, ← Equiv.sum_comp p] at e
    simp only [map_eq_zero_iff _ (turn L p).injective, ← turn_axis, ← map_add, ← map_sub] at e
    exact e
  exact (Equiv.sum_comp (turn L p).toEquiv propagator).trans (green_sum L)

theorem turn_normal (p : Equiv.Perm Axis) (x : Point L) :
    periodic L (p l) (p l) (turn L p x) = periodic L l l x := by
  simp only [periodic, kernel, source, Pi.sub_apply, if_true, back, diff, periodic_eq,
    impulse, map_eq_zero_iff _ (turn L p).injective, ← turn_axis, ← map_neg, ← map_add, turn_green]

theorem periodic_contact (L : ℕ+) :
    periodic L l l 0 = (2/3) * (1 - 1/(L:ℂ)^3) := by
  have e : ∀ i, periodic L i i 0 = periodic L l l 0 := by
    intro i
    simpa using turn_normal l (Equiv.swap l i) (0 : Point L)
  have t := periodic_trace L
  simp only [e, Fin.sum_univ_three] at t
  linear_combination t / 3

#print axioms turn_axis
#print axioms turn_green
#print axioms turn_normal
#print axioms periodic_contact

end YMCS.Curvature
