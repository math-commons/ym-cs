import JetSplitPrice
import JetShadeWindow
/-!
# The five Gaussian terms along the same linked signed history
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
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

def splitCost (r : Rule p) :=
  r.meanPrice * reserve r.c 0 + r.pairPrice * reserve r.c 3

def tests (i : Fin (h.n+1)) :=
  (t.edge i).w.splitTests (t.edge i).d (t.onInput i) (t.priorBond i)

abbrev Readings := ∀ i, (t.tests i).Terms

theorem readings : Nonempty t.Readings := by
  exact ⟨fun i => Classical.choice (t.tests i).available⟩

variable (v : t.Readings)

lemma ratio_eq (i : Fin (h.n+1)) :
    h.x i = (t.edge i).w.x := by
  rw [h.physical.spacing i,(t.edge i).output (t.same i)]
  rfl

lemma increment_eq (i : Fin (h.n+1)) :
    h.increment i = (t.edge i).w.increment (t.edge i).d :=
  (t.edge i).apply (t.same i)
    (fun y u => u.change+y.value = (t.edge i).w.increment (t.edge i).d) rfl

theorem cost_at (i : Fin (h.n+1)) :
    |(h.increment i).im - (v i).total| ≤
      r.meanPrice*z^2*(h.x i*exp (-(r.c*h.x i))) +
      r.pairPrice*z^2*(h.x i^4*exp (-(r.c*h.x i))) := by
  rw [t.ratio_eq,t.increment_eq]
  exact (t.edge i).w.split_error (t.edge i).d (t.onInput i) (t.priorBond i) (v i)

theorem cost :
    (∑ i, |(h.increment i).im - (v i).total|) ≤ splitCost r*z^2 := by
  have m := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps r.decay 0)
    (mul_nonneg r.meanPrice_pos.le (sq_nonneg z))
  have n := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps r.decay 3)
    (mul_nonneg r.pairPrice_pos.le (sq_nonneg z))
  rw [mul_sum] at m n
  have u := add_le_add m n
  simp only [Nat.zero_add,pow_one,← sum_add_distrib] at u
  exact (sum_le_sum fun i _ => t.cost_at v i).trans (u.trans_eq (by unfold splitCost; ring))

#print axioms readings
#print axioms cost_at
#print axioms cost
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
