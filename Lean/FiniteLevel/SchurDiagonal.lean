import SchurLadder
/-!
# Matched completion from the diagonal Hessian identity and a prediction residual
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace


variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {q : X → X → ℝ} {p : Y → Y → ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Energy (q : X → X → ℝ) : Prop where
  symm : ∀ a b, q a b = q b a
  add : ∀ a b c, q (a+b) c = q a c + q b c

lemma Energy.expand (f : Energy q) (a b : X) :
    q (a+b) (a+b) = q a a + 2*q a b + q b b := by
  rw [f.add, f.symm a, f.symm b (a+b), f.add, f.add, f.symm b a]
  ring

structure Diagonal (q : X → X → ℝ) (p : Y → Y → ℝ) (R : Y → H → X)
    (P : X →+ Y) (cost : Y → ℝ) : Prop where
  fine : Energy q
  coarse : Energy p
  zero : cost 0 = 0
  add : ∀ z k y h, R (z+y) (k+h) = R z k + R y h
  covers : ∀ x, ∃ b, Same q b x ∧ ∀ y, ∃ h, R y h = b
  square : ∀ z k, q (R z k) (R z k) + cost (z - P (R z k)) = p z z + ‖k‖^2

variable {R : Y → H → X} {P : X →+ Y} {cost : Y → ℝ}

theorem Diagonal.polar (d : Diagonal q p R P cost) (z : Y) (k : H) {y : Y} {h : H}
    (a : P (R y h) = y) : q (R z k) (R y h) = p z y + ⟪h,k⟫ := by
  have b := d.square (z+y) (k+h)
  have c := d.square y h
  rw [d.add, d.fine.expand, map_add, a, add_sub_add_right_eq_sub, d.coarse.expand,
    norm_add_sq_real] at b
  rw [a,sub_self,d.zero] at c
  rw [real_inner_comm]
  linarith only [b,c,d.square z k]

theorem Diagonal.matched (d : Diagonal q p R P cost) : Matched q p R := by
  refine ⟨d.fine.symm,d.coarse.symm,fun x => ?_⟩
  obtain ⟨b,t,g⟩ := d.covers x
  obtain ⟨h,u⟩ := g (P b)
  exact ⟨P b,h,by rwa [u],fun z k => d.polar z k (by rw [u])⟩

#print axioms Energy.expand
#print axioms Diagonal.polar
#print axioms Diagonal.matched

end YMCS.Curvature.Block
