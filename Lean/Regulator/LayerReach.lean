import LayerInterval
import WilsonGrid
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {d : ℝ}
lemma hop_range (V : Field N) (i : Axis) : FiniteRange (kernel V i) 1 := by
  intro a b h
  have f : step a.1 i ≠ b.1 := by
    intro e
    have t := step_len a.1 i
    rw [e] at t
    exact h.not_ge t
  have g : step b.1 i ≠ a.1 := by
    intro e
    have t := step_len b.1 i
    rw [e,dist_comm] at t
    exact h.not_ge t
  simp [kernel,hop,shift,f,g]

lemma one_range (N : Shape) (p : 0 ≤ d) : FiniteRange (1 : Kernel N) d := by
  intro a b h
  apply one_apply_ne
  rintro rfl
  exact h.not_ge (by rw [dist_self]; exact p)

lemma pow_range (V : Field N) (i : Axis) (n : ℕ) :
    FiniteRange (kernel V i ^ n) n := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero]; exact one_range _ le_rfl
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    exact range_mul ih (hop_range _ _)

lemma range_diff (p : FiniteRange A d) (q : FiniteRange B d) : FiniteRange (A-B) d := by
  intro a b h
  rw [Matrix.sub_apply,p _ _ h,q _ _ h,sub_zero]

lemma range_plus (p : FiniteRange A d) (q : FiniteRange B d) : FiniteRange (A+B) d := by
  intro a b h
  rw [Matrix.add_apply,p _ _ h,q _ _ h,add_zero]

lemma range_mask (p : FiniteRange A d) (f : Site N → Prop) : FiniteRange (screen f * A) d := by
  intro a b h
  rw [screen_left,p _ _ h,ite_self]

lemma reach_wider {e : ℝ} (p : FiniteRange A d) (h : d ≤ e) : FiniteRange A e :=
  fun a b w => p a b (lt_of_le_of_lt h w)
end
end YMCS.Torus.WilsonFree.Layers
