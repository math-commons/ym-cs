import JetCarryProbe
/-!
# Controlling one-point constants from the stopping grid back to the ultraviolet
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
def Rule.back (r : Rule p) (m : ℝ) := (12+m) * r.cap

lemma Rule.back_pos {r : Rule p} {m : ℝ} (h : 0 ≤ m) : 0 < r.back m := by
  have := r.cap_pos
  unfold Rule.back
  positivity

/-- Difference of a normalized mean from its value at the identity.
No bound on the absolute value of either term is required. -/
def Back (r : Rule p) (X : Locations 2) (z m : ℝ) (Y : Field M → ℝ) (β : ℝ)
    (I : Laws M) :=
  ∀ d : State r X z Y β, ∀ i, ‖I.normalizedProbe (d.φ i) - d.φ i 1‖ ≤ r.back m * units z β

theorem back_stop {r : Rule p} {X : Locations 2} {z m γ ξ G C ρ : ℝ} {W : Laws N}
    {I J : Laws M} {j : ℕ}
    (hz : 0 < z) (h : 0 < ρ) (q : GridReceipt p γ ξ G C ρ j β W I J)
    (hM : 1+exp (massPrice p G C β M) ≤ m) : Back r X z m Y β I := by
  intro d i
  have t := units_pos hz q.pos
  have a := (d.span i).terminal (mul_pos r.cap_pos t).le q h
  unfold center at a
  rw [subtract_probe _ (norm_pos_iff.mp q.weight.1) (d.regular i).1] at a
  refine a.trans ?_
  rw [Rule.back,mul_assoc (12+m),mul_comm (12+m)]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos r.cap_pos t).le

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)
variable {m : ℝ}

lemma rough_mean (u : w.Follows d e) (i : Fin 2) :
    ‖w.I.normalizedProbe (d.φ i) - w.whole.normalizedProbe (e.φ i)‖ ≤
      5*(r.cap * units z w.β) := by
  have t := units_pos w.hz w.prev.pos
  have := r.cap_pos
  exact (w.compare_mean d e u i).trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos (exponent_pos _ w.pos) w.fp).le)))

theorem backward (hm : 0 ≤ m) (h : Back r X z m w.D.output w.F w.whole) :
    Back r X z m w.Y w.β w.I := by
  intro d i
  obtain ⟨e,u⟩ := w.grow d
  refine (norm_sub_le_norm_sub_add_norm_sub _ (w.whole.normalizedProbe (e.φ i)) _).trans
    ((add_le_add (w.rough_mean d e u i) ((norm_sub_le_norm_sub_add_norm_sub _ (e.φ i 1) _).trans
      (add_le_add (h e i) (w.drift_bound d e u i)))).trans ?_)
  have a := mul_le_mul_of_nonneg_left w.scaled r.cap_pos.le
  have b := mul_le_mul_of_nonneg_left w.scaled (mul_nonneg hm r.cap_pos.le)
  have c := mul_pos r.cap_pos (units_pos w.hz w.fp)
  have f := mul_nonneg hm (mul_pos r.cap_pos (units_pos w.hz w.prev.pos)).le
  unfold Rule.back
  linarith only [a,b,c,f]

#print axioms back_stop
#print axioms backward
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
