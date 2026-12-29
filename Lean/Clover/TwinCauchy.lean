import TwinShift
/-!
# Comparison in squared norm at the cost of a translated Gaussian bound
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


lemma young {a b c d : ℝ} (hc : 0 < c) (v : a^2 ≤ b*c) :
    2*d*a ≤ d^2*c+b := by
  apply le_of_mul_le_mul_right _ hc
  nlinarith only [sq_nonneg (d*c-a),v]

lemma int_cont {E : Type} [NormedAddCommGroup E] {f : Field M → E} (h : Continuous f) :
    Integrable f (prior M) := h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem price (hs : 0 ≤ β) {U : Field M} (e : 2*β*tax U ≤ S)
    {f : Field M → ℂ} (hf : Continuous f) :
    ‖∫ Z, drift β U Z • f Z ∂prior M‖^2 ≤
      exp S * (∫ Z, ‖f Z‖^2 ∂noise M β) := by
  let D := ‖∫ Z, drift β U Z • f Z ∂prior M‖
  have b := drift_cont β U
  have a := drift_cont β (U^2)
  have c : Continuous fun Z => densityN β Z * ‖f Z‖^2 :=
    (density_cont _).mul (hf.norm.pow _)
  have t (Z : Field M) : 2*D*‖drift β U Z • f Z‖ ≤
      D^2*drift β (U^2) Z + exp S*(densityN β Z * ‖f Z‖^2) := by
    apply young (drift_pos _ _ _)
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (drift_pos _ _ _).le]
    refine (mul_le_mul_of_nonneg_right (drift_sq hs e Z) (sq_nonneg ‖f Z‖)).trans_eq ?_
    ring
  have h : 2*D*D ≤
      ∫ Z, D^2*drift β (U^2) Z + exp S*(densityN β Z*‖f Z‖^2) ∂prior M := by
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (mul_nonneg (by norm_num) (norm_nonneg _))).trans ?_
    rw [← integral_const_mul]
    exact integral_mono ((int_cont (b.smul hf)).norm.const_mul _)
      (((int_cont a).const_mul _).add ((int_cont c).const_mul _)) t
  rw [integral_add ((int_cont a).const_mul _) ((int_cont c).const_mul _),
    integral_const_mul,integral_const_mul,drift_unit,mul_one] at h
  rw [frame_integral]
  simp only [smul_eq_mul]
  change D^2 ≤ _
  linarith only [h]

#print axioms price

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
