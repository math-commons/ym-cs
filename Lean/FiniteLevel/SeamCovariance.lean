import SeamSpectrum
/-!
# A translation at the entrance to a finite strip
Only covariance of the integrated Gram kernel is needed. A chosen
factor Q need not implement a cyclic group action on its auxiliary index.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open Matrix MeasureTheory Torus.Bridge Torus.Bridge.Strip WilsonSlice
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.Operator
attribute [local instance] mENorm
variable {X I J : Type} [TopologicalSpace X] [MeasurableSpace X]
  [Fintype I] [Fintype J] {μ : Measure X} {q : ℕ}
  {Q : X → Matrix I J ℂ} {M : X → Matrix J J ℂ}

structure Motion (q : ℕ) (μ : Measure X) (J : Type) [Fintype J] where
  shift : ℤ → X → X
  spin : ℤ → Matrix J J ℂ
  zero : ∀ x, shift 0 x = x
  add : ∀ m n x, shift (m+n) x = shift m (shift n x)
  period : Function.Periodic shift (q:ℤ)
  cont : ∀ m, Continuous (shift m)
  law : ∀ m, MeasurePreserving (shift m) μ μ
  multiply : ∀ m n, spin (m+n) = spin m * spin n
  adjoint : ∀ m, (spin m)ᴴ = spin (-m)
  cycle : Function.Periodic spin (q:ℤ)

variable {u : Motion q μ J}

structure Covariant (u : Motion q μ J) (Q : X → Matrix I J ℂ)
    (M : X → Matrix J J ℂ) : Prop where
  width : 0 < q
  links : Continuous Q
  slice : Continuous M
  positive : ∀ x, (M x).PosSemidef
  identity : ∀ x, M x * u.spin 0 = M x
  transport : ∀ m x, M (u.shift m x) * u.spin m = u.spin m * M x
  kernel : ∀ m x y, (Q (u.shift m x))ᴴ * Q (u.shift m y) * u.spin m =
    u.spin m * ((Q x)ᴴ * Q y)

def entrance (u : Motion q μ J) (Q : X → Matrix I J ℂ)
    (M : X → Matrix J J ℂ) (m : ℤ) (x : X) :=
  Q x * M x * u.spin m * (Q (u.shift (-m) x))ᴴ

lemma Motion.cancel (u : Motion q μ J) (m : ℤ) (x : X) :
    u.shift (-m) (u.shift m x) = x := by rw [← u.add,neg_add_cancel,u.zero]

omit [Fintype I] in
lemma entrance_period (u : Motion q μ J) (Q : X → Matrix I J ℂ)
    (M : X → Matrix J J ℂ) :
    Function.Periodic (entrance u Q M) (q:ℤ) := by
  intro m
  funext x
  rw [entrance,entrance,u.cycle m,show -(m+(q:ℤ)) = -m-q by abel,u.period.sub_eq]

namespace Covariant

lemma plain (a : Covariant u Q M) (x : X) :
    entrance u Q M 0 x = Q x * M x * (Q x)ᴴ := by
  rw [entrance,neg_zero,u.zero,Matrix.mul_assoc (Q x) (M x),a.identity]

lemma reverse (a : Covariant u Q M) (m : ℤ) (x : X) :
    (entrance u Q M m (u.shift m x))ᴴ = entrance u Q M (-m) x := by
  simp only [entrance,u.cancel,conjTranspose_mul,conjTranspose_conjTranspose,u.adjoint,
    (a.positive _).isHermitian.eq,neg_neg]
  have e := a.transport (-m) (u.shift m x)
  rw [u.cancel] at e
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (u.spin (-m)) (M _),← e]

theorem pair (a : Covariant u Q M) (m n : ℤ) (x y : X) :
    entrance u Q M m x * entrance u Q M n (u.shift n y) =
    entrance u Q M (m+n) x * entrance u Q M 0 y := by
  have e := a.kernel n (u.shift (-(m+n)) x) y
  rw [← u.add,show n+ -(m+n) = -m by abel] at e
  rw [a.plain,entrance,entrance,entrance,u.cancel,u.multiply,
    Matrix.mul_assoc (Q (u.shift n y)) (M _),a.transport]
  simpa only [Matrix.mul_assoc] using congrArg
    (fun D => Q x * M x * u.spin m * D * M y * (Q y)ᴴ) e

end Covariant
end Momentum

#print axioms Momentum.Motion.cancel
#print axioms Momentum.entrance_period
#print axioms Momentum.Covariant.plain
#print axioms Momentum.Covariant.reverse

#print axioms Momentum.Covariant.pair
end FiveBox
end YMCS.Marked.FiniteLevel
