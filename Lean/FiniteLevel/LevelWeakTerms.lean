import LevelBendBox
import ContourPhysical
/-!
# Local quadratic bounds only on the physical ball
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
structure Terms (ι α E : Type) [NormedAddCommGroup E] [MeasurableSpace E] (r : ℝ) where
  S : α → Finset ι
  some : ∀ a, (S a).Nonempty
  B : α → ℝ
  nn : ∀ a, 0 ≤ B a
  f : α → (ι → E) → ℂ
  meas : ∀ a, Measurable (f a)
  dep : ∀ a X Y, (∀ i ∈ S a, X i = Y i) → f a X = f a Y
  quad : ∀ a X, (∀ i, ‖X i‖ ≤ r) → ∀ b : ℝ, 1 ≤ b →
    (∀ i ∈ S a, ‖X i‖ ≤ b) → ‖f a X‖ ≤ B a * b^2

def cut (r : ℝ) (w : E) := if ‖w‖ ≤ r then w else 0

def Q (r : ℝ) (w : E) := max 1 ‖cut r w‖

omit [MeasurableSpace E] in
lemma cut_size (hr : 0 < r) (w : E) : ‖cut r w‖ ≤ r := by
  unfold cut
  split
  · assumption
  · simpa using hr.le

lemma cut_meas [BorelSpace E] (r : ℝ) : Measurable (cut (E:=E) r) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

lemma Q_meas [BorelSpace E] (r : ℝ) : Measurable (Q (E:=E) r) :=
  measurable_const.max (cut_meas r).norm

omit [MeasurableSpace E] in
lemma Q_eq (w : E) (h : w ∈ Metric.closedBall (0:E) r) : Q r w = max 1 ‖w‖ := by
  simp only [Metric.mem_closedBall,dist_zero_right] at h
  rw [Q,cut,if_pos h]

#print axioms Q_meas
#print axioms Q_eq

end Weak

end YMCS.Level.PureGuard
