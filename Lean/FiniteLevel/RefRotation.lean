import CurlGreen
/-!
# Transverse symmetry from the unique zero-mean Poisson solution
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.Strip
open FiveBox Torus
variable {L : ℕ+} {m p q : ℕ}


def swapXY (L : ℕ+) : Equiv.Perm (Point L) :=
  ⟨fun x a => x (Equiv.swap 0 1 a),fun x a => x (Equiv.swap 0 1 a),
    fun x => by
      ext a
      fin_cases a <;> rfl, fun x => by
      ext a
      fin_cases a <;> rfl⟩

lemma swap_add (x y : Point L) : swapXY L (x+y) = swapXY L x + swapXY L y := rfl
lemma swap_sub (x y : Point L) : swapXY L (x-y) = swapXY L x - swapXY L y := rfl
lemma swap_step (L : ℕ+) (a : Axis) : swapXY L (stepVec L a) = stepVec L (Equiv.swap 0 1 a) := by
  ext b
  change (Pi.single a (1:ZMod L.val) : Axis → ZMod L.val) (Equiv.swap 0 1 b) =
    (Pi.single (Equiv.swap 0 1 a) (1:ZMod L.val) : Axis → ZMod L.val) b
  have e : Equiv.swap (0:Axis) 1 b = a ↔ b = Equiv.swap 0 1 a := by revert a b; decide
  by_cases h : b = Equiv.swap 0 1 a
  · rw [e.mpr h,Pi.single_eq_same,h,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne (mt e.mp h),Pi.single_eq_of_ne h]

theorem green_xy (x : Point L) : propagator (swapXY L x) = propagator x := by
  suffices (fun z : Point L => propagator (swapXY L z)) = propagator from congrFun this x
  apply green_unique
  · intro z
    have t := laplace_green (swapXY L z)
    have v : swapXY L z = 0 ↔ z = 0 := by
      change swapXY L z = swapXY L 0 ↔ _
      exact (swapXY L).injective.eq_iff
    simp only [v] at t
    simp only [laplace,swap_add,swap_sub,swap_step]
    exact (Equiv.sum_comp (Equiv.swap (0:Axis) 1) (fun a =>
      2*propagator (swapXY L z) - propagator (swapXY L z+stepVec L a)
        - propagator (swapXY L z-stepVec L a))).trans t
  exact (Equiv.sum_comp (swapXY L) propagator).trans (green_sum L)

def axial (L : ℕ+) (p q : ℕ) := alongZ L p - alongZ L q
def stencil (a : Axis) (x : Point L) :=
  2*propagator x - propagator (x + stepVec L a) - propagator (x - stepVec L a)

lemma transverse (L : ℕ+) (p q : ℕ) :
    stencil 1 (axial L p q) = stencil 0 (axial L p q) := by
  have s (n : ℕ) : swapXY L (alongZ L n) = alongZ L n := by
    have e : swapXY L (alongZ L n) = n • swapXY L (stepVec L 2) := rfl
    rw [e,swap_step,show Equiv.swap (0:Axis) 1 2 = 2 by decide]
    rfl
  have f : swapXY L (axial L p q) = axial L p q := by rw [axial,swap_sub,s,s]
  unfold stencil
  rw [← green_xy (axial L p q + stepVec L 0),← green_xy (axial L p q - stepVec L 0),
      swap_add,swap_sub,swap_step,f,Equiv.swap_apply_left]

#print axioms green_xy
#print axioms transverse

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.Strip
