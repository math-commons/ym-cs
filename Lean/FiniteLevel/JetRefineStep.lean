import JetRefineCharge
/-!
# All orders for the centered source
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
open YMCS.Curvature.Scales
namespace Rule
variable (r : Rule p)
def major (n : ℕ) (x : ℝ) :=
  r.payMean n*(x^3*exp (-(r.c*x))) + r.payPair n*(x^6*exp (-(r.c*x)))
def mass (n : ℕ) :=
  r.payMean n * YMCS.Curvature.Scales.reserve r.c 2 +
  r.payPair n * YMCS.Curvature.Scales.reserve r.c 5

lemma major_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < r.major n x := by
  have := r.mean_pos n
  have := r.pair_pay_pos n
  unfold major
  positivity

lemma major_sum {m : ℕ} {x : ℕ → ℝ} (t : Cascade m x) (n : ℕ) :
    (∑ i : Fin m, r.major n (x i)) ≤ r.mass n := by
  have a := mul_le_mul_of_nonneg_left (fin_scales t r.decay 2) (r.mean_pos n).le
  have b := mul_le_mul_of_nonneg_left (fin_scales t r.decay 5) (r.pair_pay_pos n).le
  rw [mul_sum] at a
  rw [mul_sum] at b
  have u := add_le_add a b
  rw [← sum_add_distrib] at u
  exact u
end Rule

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)
variable (v : PairStep.Inherited.Resolution (w.old d))
  {u : AngleSlot w.M → ℝ}

theorem high_raw (b : ‖u‖ ≤ p.c) (n : ℕ) :
    ‖w.connected d (expPoint (M:=w.M) p.t u) - d.ψ (w.lift (expPoint p.t u)) -
      w.contribution d v n u‖ ≤ (r.major n w.x / w.F^n) := by
  have h := (v.passed_estimate (u:=u) b (1+n)).trans (w.high_mean d n)
  have k := (v.direct_estimate (u:=u) b (2+n)).trans (w.high_pair d n)
  rw [w.edge.center.read d.valid.2 b,connected,PairStep.Inherited.combined,
    add_sub_right_comm,contribution,add_sub_add_comm,Rule.major,add_div]
  exact (norm_add_le _ _).trans (add_le_add h k)

theorem high_origin (n : ℕ) :
    ‖w.increment d - w.contribution d v n 0‖ ≤ (r.major n w.x / w.F^n) := by
  have h := w.high_raw d v (u:=0) (by simpa using p.room.live.le) n
  rw [w.edge.center.read d.valid.2 (by simpa using p.room.live.le),
    Continuation.exp_zero,center_one,d.zero,sub_zero] at h
  have q := w.at_identity d
  rw [← q]
  exact h

theorem high_centered (f : w.Follows d e) (b : ‖u‖ ≤ p.c) (n : ℕ) :
    ‖e.ψ (expPoint p.t u) - d.ψ (w.lift (expPoint p.t u)) -
      w.centeredAt d v n u‖ ≤ 2*(r.major n w.x / w.F^n) := by
  have h := w.high_raw d v b n
  have k := w.high_origin d v n
  have q := w.at_identity d
  rw [f.centered _ (in_patch ⟨u,b,rfl⟩),q,centeredAt,two_mul]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add h k))
  congr 1
  ring!

#print axioms high_raw
#print axioms high_origin
#print axioms high_centered

end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
