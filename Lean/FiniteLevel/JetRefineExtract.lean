import JetRefineCore
import JetRefineRay
/-!
# Extracting the exact quadratic piece with a controlled field error
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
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
open Carry
variable {k : ℤ} (s : PairStep k)

open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Degrees
variable {n : ℕ}
    {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ} {w : Fin n → ℝ}
    {D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)}


variable (r : JointRows s.p s.E s.ε φ w D q) (i : Fin n)
    (X : Modes s.l s.M) (hx : X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))

include hx r in
theorem piece_size :
    ‖Torus.WilsonLoop.Marked.piece s.p.s₂ s.ε 0 (D i) 2 X‖ ≤ 1 := by
  refine (Ray.piece_bound _ _ _ _ _ ?_ (high_unit s.src X hx) 2).trans (s.unit_row r i)
  intro a; simp

include hx in
theorem extract (wp : 0 < w i) (b : 1 ≤ s.β) (m : ℕ) {C : ℝ} {g : s.InputField}
    (e : s.Near (φ i) g (C / s.β^(4*m))) :
    ‖(w i:ℂ) * Torus.WilsonLoop.Marked.piece s.p.s₂ s.ε 0 (D i) 2 X -
      s.response (s.probeCore r) g m X‖ ≤ (w i + 2*C) / s.β^(2*m) := by
  have u : 0 < s.β := one_pos.trans_le b
  have live : 0 < 1/s.β^m := by positivity
  have small := one_div_le_one_div_of_le one_pos (one_le_pow₀ (n:=m) b)
  rw [div_one] at small
  obtain ⟨c,k⟩ := (r.2 0 (by simpa using s.p.room.live.le)).choose_spec
  have read (z : ℝ) (hz : |z| ≤ 1) :
      s.explore (s.probeCore r) (φ i) X z =
        (w i:ℂ) * (BoundMarks.value s.p.s₂ s.ε (z • X) 0 (D i) + c i) := by
    have t := k i _ (Ray.ball_scale X hx hz)
    simp only [Pi.zero_apply,Complex.ofReal_zero] at t
    exact t
  have a := Ray.quadratic s.p.s₂ s.ε 0 (D i) X (by intro a; simp)
    (high_unit s.src X hx) live small wp (s.unit_row r i) read
  rw [← Probe.cost u m]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a ?_)
  exact Probe.stability live small (fun z hz => e _ _ (Ray.ball_scale X hx hz))

#print axioms extract
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
