import SignedFiveLeak
import SignedFiveDiscount
/-! Relate the incoming and noise thresholds to the prescribed coarse face radius. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}

def enlargement (l : ℕ+) := (4*(l.val:ℝ))^2 + 4*(1+2*(14*(l.val:ℝ))^2)
def portion (l : ℕ+) := 1/(enlargement l)^2

lemma portion_pos (l : ℕ+) : 0 < portion l := by
  unfold portion enlargement
  positivity

lemma allocated (l : ℕ+) (b : 0 ≤ t) :
    (coarseLimit l (portion l*t) (portion l*t))^2/2 = t := by
  have a : 0 < enlargement l := by unfold enlargement; positivity
  have d := portion_pos l
  have q (u : ℝ) : coarseLimit l u u = enlargement l * Real.sqrt (2*u) := by
    unfold coarseLimit mismatchLimit legPrice enlargement
    ring
  rw [q,mul_pow,Real.sq_sqrt (by positivity),portion]
  field_simp

lemma Facial.pay_box (h : Facial x f) (p : 0 ≤ s) (l : ℕ+) :
    Box (spanFine l) (fun U => (patchPay l p x f U:ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (patch_meas _ _ _ _),fun U => ?_,?_⟩
  · rw [Complex.norm_real,patchPay,Real.norm_of_nonneg ((pulled l p f).lo _)]
    exact (pulled l p f).hi _
  exact fun _ _ a => congrArg Complex.ofReal (h.patch_eq p a)

lemma Strong.forward {u : ℝ} (q : Strong (Cells.fine l M) β k (spanFine l) (portion l*t) u)
    (p : 0 ≤ s) (h : Facial x f) (e : Forces x t f)
    (b : 0 ≤ t) (a : noiseCost M s (portion l*t) ≤ u)
    {J : Field (Cells.fine l M) → ℂ} (j : Box (spanFine l) J) :
    ‖expectation β k (fun U => J U * (patchPay l p x f U:ℂ))‖ ≤ 3*u := by
  apply q _ (j.multiply (h.pay_box p l))
  intro U d
  rw [norm_mul,Complex.norm_real,patchPay,Real.norm_of_nonneg ((pulled l p f).lo _)]
  exact (mul_le_of_le_one_left ((pulled l p f).lo _) (j.small U)).trans
    ((e.leak p (mul_nonneg (portion_pos l).le b) (allocated l b).le U d).trans a)

end YMCS.Marked.Shell.LocalPhase
end
