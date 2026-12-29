import LayerGap
import TorusCells
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

def screen (f : Site N → Prop) : Kernel N :=
  Matrix.diagonal fun a => if f a.1 then 1 else 0

lemma screen_left (f : Site N → Prop) (A : Kernel N) (a b : State N) :
    (screen f * A) a b = if f a.1 then A a b else 0 := by
  rw [screen,diagonal_mul]
  split <;> simp

lemma screen_right (f : Site N → Prop) (A : Kernel N) (a b : State N) :
    (A * screen f) a b = if f b.1 then A a b else 0 := by
  rw [screen,mul_diagonal]
  split <;> simp

lemma screen_cut (f : Site N → Prop) : Cut (screen f) := by
  constructor
  · ext a b
    rw [screen_left]
    split
    · rfl
    · rename_i h
      simp [screen,diagonal_apply,h]
  · ext a b
    by_cases h : a = b
    · subst b
      simp [screen,apply_ite star]
    · simp [screen,h,Ne.symm h]

lemma screen_times (f g : Site N → Prop) :
    screen f * screen g = screen (fun x => f x ∧ g x) := by
  ext a b
  rw [screen_left]
  by_cases h : a = b
  · subst b
    by_cases u : f a.1 <;> simp [screen,u]
  · simp [screen,h]

lemma screen_commute (f : Site N → Prop)
    (p : ∀ a b : State N, A a b ≠ 0 → (f a.1 ↔ f b.1)) : Commute (screen f) A := by
  change screen f * A = A * screen f
  ext a b
  rw [screen_left,screen_right]
  by_cases h : A a b = 0
  · simp [h]
  · rw [p a b h]

lemma screens (f g : Site N → Prop) : Commute (screen f) (screen g) := by
  change screen f * screen g = screen g * screen f
  rw [screen_times,screen_times]
  exact congrArg screen (funext fun x => propext and_comm)
end
end YMCS.Torus.WilsonFree.Layers
