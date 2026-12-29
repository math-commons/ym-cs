import TwinVariance
/-!
# Move a translated noise average back to the original probability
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


lemma translated (p : Continuous T) (q : Carries T) (β : ℝ) (U : Field M)
    (f : Field N → ℂ) (c : Continuous f) :
    (∫ Z, drift β U Z • f (T Z) ∂prior M) =
      ∫ Z, f (T U * T Z) ∂noise M β := by
  obtain ⟨K,h⟩ := q U (T U)
  have j : MeasurePreserving (fun Z => K*Z*K⁻¹*U) (prior M) (prior M) := by
    simpa only [mul_assoc] using
      (show MeasurePreserving (fun Z => K*Z*(K⁻¹*U)) (prior M) (prior M) from
        Slice.fixed_frame K (K⁻¹*U))
  have i : Integrable (fun Z => drift β U Z • f (T Z)) (prior M) :=
    int_cont ((drift_cont _ _).smul (c.comp p))
  rw [← Momentum.rearranged j i,frame_integral]
  simp only [drift,h,mul_inv_cancel_right,inv_mul_cancel_right,conjugate]

def response (T : Field M → Field N) (I : Laws M) (b : Tag N n) (G : Field N) :=
  coeff (fun V => G*T V) I b

lemma response_cont (h : Measurable T) (I : Laws M) (b : Tag N n) :
    Continuous (response T I b) := by
  apply continuous_of_dominated (bound:=fun U => ‖I.a U‖)
    (F:=fun G V => (tag b (G*T V):ℂ)*I.a V)
  · exact fun G => (int (T:=fun U => G*T U) (measurable_const.mul h) I b).aestronglyMeasurable
  · exact fun G => Eventually.of_forall fun U => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (unit _ _)
  · exact I.ia.norm
  exact Eventually.of_forall fun U =>
    ((Complex.continuous_ofReal.comp (tag_cont b)).comp (continuous_id.mul
      continuous_const)).mul continuous_const

lemma response_cost (h : Measurable T) (I : Laws M) (n : ℕ) (G : Field N) :
    ∑ b : Tag N n, ‖response T I b G‖^2 = cost n T I :=
  rotate h I G n

#print axioms translated
#print axioms response_cont

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
