import JetPairLayer
import JetPulseRead
/-!
# No linear marked letter at the physical origin

This uses global gauge invariance of the incoming field, the actual
motion of the core, and the joint readout on the real high box.
It applies at any step and to an inherited connected field.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Degrees
variable {k : ℤ} (s : PairStep k) {n : ℕ}
    {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ} {w : Fin n → ℝ}
    {D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)}

theorem no_linear (r : JointRows s.p s.E s.ε φ w D q) (wp : ∀ i, 0 < w i)
    (gauge : ∀ i, GaugeFixed (φ i)) (i : Fin n) (a : BoundMarks.Live s.l s.M (AngleSlot s.M))
    (lo : TwoFields.low a.val = 0) (hi : deg (TwoFields.high a.val) = 1) :
    AbsoluteSeries.entry a.val (D i) = 0 := by
  obtain ⟨e,he⟩ := single_slot hi
  let X := impulse e (s.p.ε/s.ε)
  have hr := div_pos s.p.room.scale s.pos
  have hx := impulse_box e hr.le
  obtain ⟨T,c,field⟩ := r.2 0 (by simpa using s.p.room.live.le)
  obtain ⟨g,eq⟩ := impulse_flip e
  have symm (z : ℝ) (hz : |z| ≤ 1) :
      BoundMarks.value s.p.s₂ s.ε (z • X) 0 (D i) =
        BoundMarks.value s.p.s₂ s.ε ((-z) • X) 0 (D i) := by
    have az : act g (z • X) = (-z) • X := by
      have v : act g (z • X) = z • act g X := by
        funext y
        simp [act]
      rw [v,show act g X = -X from eq _,smul_neg,neg_smul]
    have k₀ := gauge i (fun _ => g) (Comparison.displaced T s.ε (z • X))
    rw [← Torus.WilsonLoop.Marked.Ball.moved s.move T g (z • X),az,
      field i _ (Ray.ball_scale X hx (by simpa using hz : |-z| ≤ 1)),
      field i _ (Ray.ball_scale X hx hz)] at k₀
    simp only [Pi.zero_apply,Complex.ofReal_zero] at k₀
    exact (add_right_cancel (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (wp i).ne') k₀)).symm
  have t := even_ray s.p.s₂ s.ε (D i) X (high_unit s.src X hx) symm
  unfold X at t
  rw [pulse_read s.p.s₂ s.ε (D i) a e lo he] at t
  have k' := div_pos s.pos (positive_high s.p.s₂)
  exact (mul_eq_zero.mp t).resolve_left (Complex.ofReal_ne_zero.mpr (mul_pos k' hr).ne')

#print axioms no_linear
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
