import ContourJoint
/-!
# Paying a peak or a mismatch on a real symmetric difference
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Real
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p c : ℝ}

structure Guard (X Y : Type*) where
  small : Set X
  large : Set X
  accept : Set (X × Y)
  fail : Set Y
  beyond : Set X
  inside : small ⊆ large
  forward : ∀ x ∈ small, ∀ y ∉ fail, (x,y) ∈ accept
  out : ∀ x y, (x,y) ∈ accept → x ∈ beyond
  room : large ⊆ beyond

namespace Guard
variable (u : Guard X Y) (w : X → ℂ)
def cap := {z : X × Y | z.1 ∈ u.large}
def base (z : X × Y) := w z.1
def peak := (u.beyond \ u.small).indicator (fun x => ‖w x‖)
def charge (z : X × Y) :=
  u.peak w z.1 + u.fail.indicator (fun _ => ‖w z.1‖) z.2

section
omit [MeasurableSpace X] [MeasurableSpace Y]

lemma nonneg (z : X × Y) : 0 ≤ u.charge w z :=
  add_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)

lemma bad {x : X} {y : Y} (h : x ∈ u.beyond) (e : x ∉ u.small ∨ y ∈ u.fail) :
    ‖w x‖ ≤ u.charge w (x,y) := by
  unfold charge peak
  rcases e with g|g
  · rw [Set.indicator_of_mem (show x ∈ u.beyond \ u.small from ⟨h,g⟩)]
    exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
  rw [Set.indicator_of_mem g]
  exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)

theorem symmetric (z : X × Y) :
    ‖u.cap.indicator (base w) z - u.accept.indicator (base w) z‖ ≤ u.charge w z := by
  obtain ⟨x,y⟩ := z
  apply restrict_difference _ _ _ _ (u.nonneg w _)
  · intro a b
    apply u.bad w (u.room a)
    by_cases e : x ∈ u.small
    · exact .inr (Classical.byContradiction fun g => b (u.forward x e y g))
    exact .inl e
  intro a b
  exact u.bad w (u.out x y a) (.inl fun e => b (u.inside e))
end

end Guard

#print axioms Guard.bad
#print axioms Guard.symmetric

end YMCS.Contour
