import ProbeSeries
/-!
# Matrix coefficient letters for the actual link ensemble
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData

namespace Probe
variable {X : Type*} [Group X] {H : X → Prop} {A B : Set (X → ℝ)}
  {b d : ℝ} {i j n : ℕ}

open Matrix YMCS.LatticePaths

abbrev Links (M : Shape) := Site M × Axis
def Near (h : ℝ) (g : Field M) := ∀ e, ‖(1 : Block) - (g e).val‖ ≤ h

def entry (B : Links M → Block) (V : Field M) :=
  (∑ e, ((V e).val * B e).trace.re/2) / Fintype.card (Links M)

def letters (M : Shape) : Set (Field M → ℝ) :=
  {f | ∃ B : Links M → Block, (∀ e, ‖B e‖ ≤ 1) ∧ f = entry B}

lemma bound_letter (V : SU) (Z : Block) (hz : ‖Z‖ ≤ 1) :
    |(V.val * Z).trace.re / 2| ≤ 1 := by
  have ht : ‖V.val * Z‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by rwa [compact_unit,one_mul])
  rw [trace_fin_two, Complex.add_re,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((abs_add_le _ _).trans ?_)
  have e (i : Color) : |((V.val * Z) i i).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((YMCS.SpectralRows.entryBound ..).trans ht)
  linarith only [e 0, e 1]

lemma shift_entry (B : Links M → Block) (g : Field M) :
    (fun x => entry B (x*g)) = entry (fun e => (g e).val * B e) := by
  ext x
  unfold entry
  congr 1
  refine sum_congr rfl fun e _ => ?_
  change (((x e).val * (g e).val) * B e).trace.re / 2 = _
  rw [mul_assoc]

lemma scale_entry (B : Links M → Block) (g : Field M) (hh : 0 < h) :
    jump g (entry B) = h • entry (fun e => h⁻¹ • ((1-(g e).val)*B e)) := by
  ext x
  change entry B x - (fun y => entry B (y*g)) x = _
  rw [shift_entry, Pi.smul_apply, smul_eq_mul]
  unfold entry
  rw [← sub_div, mul_div_assoc', ← sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [mul_smul_comm,trace_smul,Complex.real_smul,Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_mul, one_mul, mul_sub,trace_sub,Complex.sub_re]
  field_simp

theorem stable_letters (M : Shape) (hh : 0 < h) : Stable (Near h) (letters M) h where
  pos := hh.le
  unit := by
    rintro _ ⟨B,hB,rfl⟩ V
    rw [entry,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Links M)))]
    refine div_le_one_of_le₀ ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
    simpa using sum_le_sum (s:=univ) (fun e _ => bound_letter (V e) (B e) (hB e))
  shift := by
    rintro _ ⟨B,hB,rfl⟩ g
    exact ⟨_, fun e => (norm_mul_le _ _).trans (by rw [compact_unit, one_mul]; exact hB _),
      shift_entry B g⟩
  rule := by
    rintro g hg T K _ t _ ⟨B,hB,rfl⟩
    rw [scale_entry _ _ hh, map_smul, smul_eq_mul, abs_mul, abs_of_pos hh]
    refine mul_le_mul_of_nonneg_left (t _ ⟨_,?_,rfl⟩) hh.le
    intro e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),inv_mul_le_iff₀ hh, mul_one]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hB _)).trans (hg _))

#print axioms stable_letters

end Probe

end YMCS.Level.PureGuard
