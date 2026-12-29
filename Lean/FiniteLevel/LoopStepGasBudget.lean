import LoopStepGasClean
/-!
# Weighted estimates for individual insertions and deletions under the simultaneous bound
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

namespace Gas
variable {E V κ : Type} [Fintype κ]

open Real

def Bound (a L : ℝ) (f : Reading E V) :=
  ∀ B v, ‖f B v‖ ≤ L * exp (a*B.card)

def Piece.size (A : Piece E V κ) :=
  exp A.slots.card * ∑ b, ‖A.coef b‖

def Piece.cost (A : Piece E V κ) :=
  A.size + ‖A.scalar‖

def Piece.drop (A : Piece E V κ) (z : ℂ) :=
  ‖Complex.exp (-(z*A.scalar)) - 1‖ + ‖z‖ * A.size

variable {a L R : ℝ} {f g : Reading E V} {A : Piece E V κ}

theorem Piece.size_nn (A : Piece E V κ) : 0 ≤ A.size := by
  unfold size
  positivity

theorem Piece.cost_nn (A : Piece E V κ) : 0 ≤ A.cost :=
  add_nonneg A.size_nn (norm_nonneg _)

theorem Piece.drop_nn (A : Piece E V κ) (z : ℂ) : 0 ≤ A.drop z :=
  add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) A.size_nn)

omit [Fintype κ] in
theorem Bound.add (u : Bound a L f) (v : Bound a R g) : Bound a (L+R) (f+g) := by
  intro B m
  rw [Pi.add_apply,Pi.add_apply,add_mul]
  exact (norm_add_le ..).trans (add_le_add (u B m) (v B m))

omit [Fintype κ] in
theorem Bound.sub (u : Bound a L f) (v : Bound a R g) : Bound a (L+R) (f-g) := by
  intro B m
  rw [Pi.sub_apply,Pi.sub_apply,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (u B m) (v B m))

omit [Fintype κ] in
theorem Bound.smul (u : Bound a L f) (z : ℂ) : Bound a (‖z‖*L) (z • f) := by
  intro B m
  rw [Pi.smul_apply,Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u B m) (norm_nonneg _)

theorem Bound.act (u : Bound a L f) (x : 0 ≤ L) (v : a ≤ 1) (A : Piece E V κ) :
    Bound a (A.size * L) (A.act f) := by
  intro B m
  by_cases h : Disjoint B A.slots
  · rw [Piece.act,if_pos h]
    refine (norm_sum_le _ _).trans ?_
    have d : L * exp (a*(B ∪ A.slots).card) ≤ L * exp (a*B.card) * exp A.slots.card := by
      rw [card_union_of_disjoint h,Nat.cast_add,mul_add,Real.exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_of_le_one_left (by positivity) v)) (mul_nonneg x (exp_pos _).le)
    calc
      _ ≤ ∑ b, ‖A.coef b‖ * (L * exp (a*B.card) * exp A.slots.card) := by
        apply sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((u _ _).trans d) (norm_nonneg _)
      _ = _ := by rw [← sum_mul,Piece.size]; ring
  rw [Piece.act_zero _ _ _ _ h,norm_zero]
  exact mul_nonneg (mul_nonneg A.size_nn x) (exp_pos _).le

theorem Bound.bracket (u : Bound a L f) (x : 0 ≤ L) (v : a ≤ 1) (A : Piece E V κ) :
    Bound a (A.cost * L) (A.bracket f) := by
  rw [Piece.cost,add_mul,Piece.bracket]
  exact (u.act x v A).sub (u.smul _)

theorem Bound.deletion (u : Bound a L f) {z : ℂ} (w : Bound a L (A.step z f))
    (x : 0 ≤ L) (v : a ≤ 1) : Bound a (A.drop z * L) (A.step z f - f) := by
  have e : A.step z f - f = (Complex.exp (-(z*A.scalar)) - 1) • f +
      z • A.act (A.step z f) := by
    rw [sub_smul,one_smul,sub_add_eq_add_sub]
    exact congrArg (· - f) (A.delete z f)
  rw [e,Piece.drop,add_mul,mul_assoc ‖z‖]
  exact (u.smul _).add ((w.act x v A).smul _)

end Gas

end Step

#print axioms Step.Gas.Bound.act
#print axioms Step.Gas.Bound.bracket
#print axioms Step.Gas.Bound.deletion
#print axioms Step.Gas.Piece.cost_nn
#print axioms Step.Gas.Piece.drop_nn

end YMCS.Torus.WilsonLoop.Time
