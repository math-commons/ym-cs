import TwinHaarMean
/-!
# A Poincaré inequality for the complete translated signal
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction


lemma best {f : Field M → ℂ} (hf : Continuous f) {b : ℂ}
    (h : (∫ Z, f Z ∂prior M) = b) (a : ℂ) :
    (∫ Z, ‖f Z‖^2 ∂prior M) ≤ ‖b‖^2 + ∫ Z, ‖f Z-a‖^2 ∂prior M := by
  have k : (∫ Z, f Z - a ∂prior M) = b-a := by
    rw [integral_sub (int_cont hf) (integrable_const _),h,integral_const,probReal_univ,one_smul]
  have r := variance (show Continuous (fun Z => f Z - a) from hf.sub continuous_const) k
  simp only [sub_sub_sub_cancel_right] at r
  rw [variance hf h] at r
  linarith only [r,sq_nonneg ‖b-a‖]

theorem poincare (h : Measurable T) (I : Laws M) (n : ℕ) {D : ℝ}
    (t : ∀ G, difference n T I G 1 ≤ D) :
    cost n T I ≤ ‖I.trace‖^2 + D := by
  have a (b : Tag N n) := best (response_cont h I b) (averaged h I b) (response T I b 1)
  have j (b : Tag N n) : Integrable (fun G => ‖response T I b G‖^2) (prior N) :=
    int_cont ((response_cont h I b).norm.pow _)
  have r (b : Tag N n) : Integrable (fun G => ‖response T I b G-response T I b 1‖^2) (prior N) :=
    int_cont (((response_cont h I b).sub continuous_const).norm.pow _)
  have w := sum_le_sum (s:=univ) fun b _ => a b
  rw [← integral_finsetSum _ (fun b _ => j b),sum_add_distrib,
    ← integral_finsetSum _ (fun b _ => r b)] at w
  simp only [response_cost h,integral_const,probReal_univ,one_smul,norm_mul,mul_pow,
    ← Finset.sum_mul] at w
  refine w.trans (add_le_add (mul_le_of_le_one_left (sq_nonneg _) (baseline_bound n N)) ?_)
  have u : Integrable (fun G => difference n T I G 1) (prior N) :=
    integrable_finsetSum _ (fun b _ => r b)
  simpa only [integral_const,probReal_univ,one_smul,difference] using
    integral_mono u (integrable_const D) t

#print axioms poincare

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
