import SlopeSymbol
import Mathlib.Analysis.Complex.RealDeriv
/-!
# Differentiating the inverse and trace of the finite spin matrix
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


def At (f : ℝ → Spinor) (d : Spinor) : Prop :=
  ∀ i j, HasDerivAt (fun t => f t i j) (d i j) 0

variable {f g : ℝ → Spinor} {A B : Spinor}

lemma fixed (A : Spinor) : At (fun _ => A) 0 := fun _ _ => hasDerivAt_const _ _

theorem At.mul (a : At f A) (b : At g B) :
    At (fun t => f t * g t) (A * g 0 + f 0 * B) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  have t := ((a i 0).fun_mul (b 0 j)).fun_add ((a i 1).fun_mul (b 1 j))
  rw [add_add_add_comm]
  exact t

theorem At.trace (a : At f A) : HasDerivAt (fun t => (f t).trace) A.trace 0 := by
  simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
  exact (a 0 0).fun_add (a 1 1)

theorem At.inverse (a : At f A) (e : ∀ t, g t * f t = 1) (h : f 0 * g 0 = 1)
    (s : ∀ i j, DifferentiableAt ℝ (fun t => g t i j) 0) :
    At g (-(g 0 * A * g 0)) := by
  let B := Matrix.of fun i j => deriv (fun t => g t i j) 0
  have b : At g B := fun i j => (s i j).hasDerivAt
  have c := b.mul a
  have p : B * f 0 + g 0 * A = 0 := by
    ext i j
    have z := c i j
    simp only [e] at z
    exact z.unique (hasDerivAt_const _ _)
  have y : B = -(g 0 * A * g 0) := by
    have z := congrArg (fun X => X*g 0) p
    simp only [Matrix.add_mul,Matrix.mul_assoc,h,Matrix.mul_one,Matrix.zero_mul] at z
    rw [Matrix.mul_assoc]
    exact eq_neg_of_add_eq_zero_left z
  rw [← y]
  exact b

theorem response {L R : Spinor} (a : At f A) (e : ∀ t, g t * f t = 1)
    (h : f 0 * g 0 = 1) (s : ∀ i j, DifferentiableAt ℝ (fun t => g t i j) 0) :
    HasDerivAt (fun t => 2 * (L * g t * R).trace)
      (-2 * (L * g 0 * A * g 0 * R).trace) 0 := by
  have v := (((fixed L).mul (a.inverse e h s)).mul (fixed R)).trace
  simpa [Matrix.mul_assoc] using v.const_mul 2

#print axioms fixed
#print axioms At.mul
#print axioms At.trace
#print axioms At.inverse
#print axioms response

end YMCS.Terminal.Band
