import CurlInverse
/-!
# Discrete summation by parts with both plaquette orientations counted once
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

variable {y : Point L} {r : Grid L}

def current (A : Links L ℝ) (x : Point L) (a b : Axis) :=
    A x a - A (x + stepVec L b) a

def action (A B : Links L ℝ) :=
    ∑ x, ∑ a, A x a * maxwell B x a

def energy (A B : Links L ℝ) :=
    (∑ x, ∑ a, ∑ b, face A x a b * face B x a b) / 2

lemma parts (A B : Links L ℝ) (a b : Axis) :
    ∑ x, A x a * (face B x a b - face B (x-stepVec L b) a b) =
      ∑ x, current A x a b * face B x a b := by
  simp only [current,mul_sub,sub_mul,sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (stepVec L b))
    (fun x => A x a * face B (x - stepVec L b) a b)]
  simp

lemma act_current (A B : Links L ℝ) :
    action A B = ∑ x, ∑ a, ∑ b, current A x a b * face B x a b := by
  unfold action maxwell
  simp only [mul_sum]
  rw [sum_comm, sum_comm (f:=fun x a => ∑ b, current A x a b * face B x a b)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,sum_comm (f:=fun x b => current A x a b * face B x a b)]
  exact sum_congr rfl fun b _ => parts A B a b

lemma local_energy (A B : Links L ℝ) (x : Point L) :
    2*(∑ a, ∑ b, current A x a b * face B x a b) =
      ∑ a, ∑ b, face A x a b * face B x a b := by
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold current face
  ring

theorem energy_eq (A B : Links L ℝ) : energy A B = action A B := by
  rw [energy,act_current,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm,mul_sum]
  exact sum_congr rfl fun x _ => (local_energy A B x).symm

#print axioms parts
#print axioms act_current
#print axioms local_energy
#print axioms energy_eq

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
