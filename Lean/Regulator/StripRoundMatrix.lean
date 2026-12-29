import StripMatrixGrid
import Mathlib.Algebra.Order.Floor.Ring
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

variable {R : ℕ} {s a b p q : ℝ}
variable (W : Boxes R)

lemma floor_pair (h : 2 ≤ s) :
    ∃ j : ℕ, 0 < j ∧ 2*(j:ℝ) ≤ s ∧ s ≤ 2*j+2 := by
  refine ⟨⌊s/2⌋₊,Nat.floor_pos.mpr (by linarith),?_,?_⟩
  · linarith [Nat.floor_le (show 0 ≤ s/2 by linarith)]
  · linarith [Nat.lt_floor_add_one (s/2)]

def side (j : ℕ) : ℝ := 2*j
lemma side_pos {j : ℕ} (h : 0 < j) : 0 < side j := by unfold side; positivity
lemma side_min {j : ℕ} (h : 0 < j) : 2 ≤ side j := by
  have t : (1:ℝ) ≤ j := by exact_mod_cast h
  unfold side; linarith

lemma exit_value {A : Mat I} {j : ℕ} (h : A ≠ 0) (u : 0 < j)
    (l : Mesh R a) (r : Mesh R b) :
    exp (side j*(log (sewn A j)/side j - a*b*W.grid.pressure (side j) a b)) *
      W.Z (side j) a b = sewn A j := by
  have g : Mesh R (side j) := even_mesh R u
  change exp (side j*(log (sewn A j)/side j-a*b*W.P (side j) a b))*_ = _
  rw [mul_sub,mul_div_cancel₀ _ (side_pos u).ne',W.den g l r,exp_sub,
      exp_log (sewn_pos h _),exp_log (W.pos _ _ _ g l r),
      div_mul_cancel₀ _ (W.pos _ _ _ g l r).ne']

variable {W} {A : Mat (W.heat a b).J}
theorem trial (w : W.Reads s a b (exp p) A)
    (h : Mesh R s) (l : Mesh R a) (r : Mesh R b) (m : 2 ≤ s) :
    ∃ t : Trial W.grid s a b p, ∀ x v, t.exit x v →
      ∃ j : ℕ, 0 < j ∧ x = side j ∧ exp v * W.Z x a b = sewn A j := by
  obtain ⟨u,⟨d⟩⟩ := w.data h l r
  obtain ⟨j,hj,lo,hi⟩ := floor_pair m
  have k : 0 < j+1 := Nat.succ_pos _
  have e : side j + 2 = side (j+1) := by simp [side,mul_add]
  have n : Mesh R (side j+2) := by rw [e]; exact even_mesh _ k
  refine ⟨⟨h,l,r,side j,even_mesh _ hj,n,side_min hj,lo,hi,_,_,d,
    log (sewn A j)/side j,log (sewn A (j+1))/side (j+1),
    sewn_norm (sewn_pos u _) hj rfl,?_⟩,?_⟩
  · rw [e]; exact sewn_norm (sewn_pos u _) k rfl
  · intro x v ex
    rcases ex with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,hj,rfl,exit_value W u hj l r⟩
    · refine ⟨_,k,e,?_⟩
      change exp ((side j+2)*(_-_)) * W.Z (side j+2) a b = _
      simp only [e]
      exact exit_value W u k l r

end Cut
end
end YMCS.StripPrice
