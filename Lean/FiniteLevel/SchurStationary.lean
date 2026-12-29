import SchurDiagonal
/-!
# A minimizing low branch with whitened high directions suffices
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {q : X → X → ℝ} {p σ : Y → Y → ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {P L : X →+ Y} {T : Y →+ X} {W : H →+ X} {S : AddSubgroup X}

structure Stationary (q : X → X → ℝ) (p σ : Y → Y → ℝ)
    (P : X →+ Y) (T : Y →+ X) (W : H →+ X) (S : AddSubgroup X) : Prop where
  fine : Energy q
  coarse : Energy p
  penalty : Energy σ
  meets : ∀ x, ∃ b ∈ S, Same q b x
  center : ∀ y, T y ∈ S
  onto : ∀ b ∈ S, ∃ h, W h = b
  minimum : ∀ y, q (T y) (T y) + σ (y-P (T y)) (y-P (T y)) = p y y
  stationary : ∀ y h, q (T y) (W h) = σ (y-P (T y)) (P (W h))
  white : ∀ h, q (W h) (W h) + σ (P (W h)) (P (W h)) = ‖h‖^2

lemma Energy.zero (a : Energy q) : q 0 0 = 0 := by
  have e := a.add 0 0 0
  rw [zero_add] at e
  linarith

lemma Energy.neg (a : Energy q) (v w : X) : q (-v) w = -q v w := by
  have e := a.add (-v) v w
  have z := a.add 0 0 w
  rw [neg_add_cancel] at e
  rw [zero_add] at z
  linarith

lemma Energy.minus (a : Energy q) (v w : X) :
    q (v-w) (v-w) = q v v - 2*q v w + q w w := by
  rw [sub_eq_add_neg,a.expand,a.neg,a.symm w (-w),a.neg,a.symm v (-w),a.neg,a.symm w v]
  ring

omit [InnerProductSpace ℝ H] in
theorem Stationary.diagonal (a : Stationary q p σ P T W S) :
    Diagonal q p (fun y h => T y + W h) P (fun z => σ z z) := by
  refine ⟨a.fine, a.coarse, a.penalty.zero, ?_, ?_, ?_⟩
  · intro z k y h
    rw [map_add,map_add]
    abel
  · intro x
    obtain ⟨b,r,t⟩ := a.meets x
    refine ⟨b,t,fun y => ?_⟩
    obtain ⟨h,u⟩ := a.onto (b-T y) (S.sub_mem r (a.center y))
    exact ⟨h, by rw [u,add_sub_cancel]⟩
  intro z k
  rw [a.fine.expand,map_add,sub_add_eq_sub_sub,a.penalty.minus,a.stationary]
  linarith only [a.white k,a.minimum z]

theorem Stationary.matched (a : Stationary q p σ P T W S) :
    Matched q p (fun y h => T y + W h) := a.diagonal.matched

#print axioms Energy.zero
#print axioms Energy.neg
#print axioms Energy.minus
#print axioms Stationary.diagonal
#print axioms Stationary.matched

end YMCS.Curvature.Block
