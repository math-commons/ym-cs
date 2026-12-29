import LevelCutThree
import LevelWeakOriginal
/-!
# Finite complex interactions vanishing to second order at a stationary point
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Station
open YMCS.Contour YMCS.Torus YMCS.Torus.Vacuum
open Cut
variable {ι α γ : Type} {r C η : ℝ} {u v : ι → Colour.Triple}
  {hr : 0 < r}
structure Blocks (ι α : Type) [Fintype ι] (r : ℝ) where
  S : α → Finset ι
  some : ∀ a, (S a).Nonempty
  B : α → ℝ
  nn : ∀ a, 0 ≤ B a
  f : α → (ι → Cut.Space) → ℂ
  reg : ∀ a Y, (∀ i, ‖Y i‖ ≤ 2*r) → AnalyticAt ℂ (f a) Y
  dep : ∀ a X Y, (∀ i ∈ S a, X i = Y i) → f a X = f a Y
  quad : ∀ a Y, (∀ i, ‖Y i‖ ≤ 2*r) → ∀ b : ℝ, 0 ≤ b →
    (∀ i ∈ S a, ‖Y i‖ ≤ b) → ‖f a Y‖ ≤ B a * b^2

def source (u v : ι → Colour.Triple) (i : ι) :=
  Cut.inject (u i) + Complex.I • Cut.inject (v i)

def path (u v : ι → Colour.Triple) (hr : 0 < r) (i : ι) := shift Cut.inject (u i) (v i) hr

def move (u v : ι → Colour.Triple) (hr : 0 < r) (x : ι → Colour.Triple) (i : ι) :=
  offset (path u v hr i) (x i)

structure Small (u v : ι → Colour.Triple) (r C η : ℝ) : Prop where
  cap : Bounded Colour.Triple C
  nn : 0 ≤ η
  small : C*η ≤ 1/2
  size : ∀ i, Cut.size (u i) (v i) ≤ η*r

theorem Small.lim (s : Small u v r C η) : η ≤ 1/2 :=
  (le_mul_of_one_le_left s.nn s.cap.1).trans s.small

theorem Small.move_le (s : Small u v r C η) (hr : 0 < r) (x : ι → Colour.Triple) (i : ι) :
    ‖move u v hr x i‖ ≤ 2*‖x i‖ := length three hr (s.size i) s.lim (x i)

#print axioms Small.move_le

end Station

end YMCS.Level.PureGuard
