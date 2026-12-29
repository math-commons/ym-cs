import TwinSecond
/-!
# A comparison of two translated densities using the double translation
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


def drift (s : ℝ) (U Z : Field M) := densityN s (Z*U⁻¹)

lemma drift_cont (s : ℝ) (U : Field M) : Continuous (drift s U) :=
  (density_cont _).comp (continuous_id.mul continuous_const)

lemma drift_pos (s : ℝ) (U Z : Field M) : 0 < drift s U Z := density_pos _ _

lemma drift_unit (s : ℝ) (U : Field M) : (∫ Z, drift s U Z ∂prior M) = 1 := by
  have e : MeasurePreserving (fun Z => Z*U⁻¹) (prior M) (prior M) := by
    simpa only [one_mul] using (show MeasurePreserving (fun Z => 1*Z*U⁻¹) (prior M)
      (prior M) from Slice.fixed_frame _ _)
  have a := Momentum.rearranged e ((density_cont s).integrable_of_hasCompactSupport
    (μ:=prior M) (.of_compactSpace _))
  have c := frame_integral (fun _ : Field M => (1:ℝ)) s
  simp only [integral_const,smul_eq_mul,mul_one,probReal_univ] at c
  exact a.trans c.symm

theorem drift_sq (hs : 0 ≤ β) {U : Field M} (e : 2*β*tax U ≤ S) (Z : Field M) :
    drift β U Z ^ 2 ≤ exp S * (densityN β Z * drift β (U^2) Z) := by
  simp only [drift,exponential,div_pow,← Real.exp_nat_mul,sq (Probe.weight M β),
    div_mul_div_comm,← Real.exp_add]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (mul_self_nonneg _)
  rw [← Real.exp_add,Real.exp_le_exp]
  have q := second_tax (Z*U⁻¹) U
  rw [inv_mul_cancel_right] at q
  rw [← inv_pow, sq U⁻¹,← mul_assoc Z]
  push_cast
  nlinarith only [e,mul_le_mul_of_nonneg_left q hs]

#print axioms drift_sq

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
