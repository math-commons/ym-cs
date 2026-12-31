import JetCarryDrift
/-!
# One-point comparison with a common constant on the two grids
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
lemma subtract_probe (I : Laws M) (h : I.trace ≠ 0) (m : Bounded f) (u : ℂ) :
    I.normalizedProbe (fun U => f U - u) = I.normalizedProbe f - u := by
  obtain ⟨D,_,b⟩ := m.bound
  exact PairStep.Inherited.Transport.recenter I h (b:=D) ⟨m.meas,b⟩ u

def exponent (l : ℕ+) (ρ : ℝ) := reduced l ρ / 8

lemma exponent_pos (l : ℕ+) {ρ : ℝ} (h : 0 < ρ) : 0 < exponent l ρ :=
  div_pos (reduced_pos l h) (by norm_num)

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)

lemma single_gap (u : w.Follows d e) (i : Fin 2) :
    FiberGap w.U.cut (heat τ w.ε) p.r₀ 0 w.J (center (d.φ i))
      (fun V => e.φ i V - d.φ i 1) := by
  intro V h
  rw [zero_mul]
  refine (norm_eq_zero.mpr (sub_eq_zero.mpr ?_)).le
  refine (push_shift w.hs d.regular w.U.cut w.J V i (fun j => d.φ j 1)).trans ?_
  have z := u.raw i V (w.inside V h)
  have g : e.φ i V * w.U.cut.applyK (heat τ w.ε) w.J.a V =
      markedPush w.U.cut (heat τ w.ε) w.J (d.φ i) V :=
    (div_eq_iff (cut_live w.cut (w.inside V h))).mp z.symm |>.symm
  rw [sub_mul,g]

lemma compare_mean (u : w.Follows d e) (i : Fin 2) :
    ‖w.I.normalizedProbe (d.φ i) - w.whole.normalizedProbe (e.φ i)‖ ≤
      5*(r.cap * units z w.β)*exp (-(exponent l ρ*w.F)) := by
  have t := FiberGap.normalized w.hs w.prev w.next w.loss w.mono w.pos
    (w.single_gap d e u i) (mul_pos r.cap_pos (units_pos w.hz w.prev.pos)).le le_rfl
    (d.span i) (w.centered_price d e u i)
  unfold center at t
  rw [subtract_probe _ (norm_pos_iff.mp w.prev.weight.1) (d.regular i).1,
    subtract_probe _ (norm_pos_iff.mp w.next.weight.1) (e.regular i).1,
    sub_sub_sub_cancel_right,zero_mul,add_zero] at t
  exact t

#print axioms single_gap
#print axioms compare_mean
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
