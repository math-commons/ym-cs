import ActualWilson
import HalfTurn
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.Vertices
open YMCS.Ward
variable {τ : ℝ} (W : Form (Slice.bare l M τ energy 1 1))

def rightAxis (i : Axis) : Colour.Triple := WithLp.toLp 2 (Scalar.basis i)

lemma reverse_axis (i : Axis) :
    Colour.adjoint (Link.flip i) (rightAxis i) = -(rightAxis i) := by
  have e : Colour.lie (-(rightAxis i)) = - Colour.lie (rightAxis i) := by
    simpa only [neg_one_smul] using Colour.times (-1) (rightAxis i)
  have a : (Link.flip i).val * ((Link.flip i)⁻¹).val = 1 :=
    congrArg Subtype.val (mul_inv_cancel (Link.flip i))
  apply Colour.faithful
  change Colour.lie (Colour.turn _ _) = _
  rw [Colour.represent,e]
  have b : (Link.flip i).val * Colour.lie (rightAxis i) =
      -(Colour.lie (rightAxis i) * (Link.flip i).val) := Link.anti i
  rw [b,neg_mul,mul_assoc,a,mul_one]

lemma pulse_axis (i : Slot l M) (t : ℝ) (j : Free l M) :
    Slice.wave (t • Scalar.basis i) j = if i.1 = j then t • rightAxis i.2 else 0 := by
  apply PiLp.ext
  intro c
  by_cases h : i.1 = j
  · simp [Slice.wave,rightAxis,Scalar.basis,h,Prod.ext_iff]
  · simp [Slice.wave,Scalar.basis,h,Prod.ext_iff]

theorem reverse_wave (i : Slot l M) (t : ℝ) :
    (fun j => high l M (fun _ => Link.flip i.2) j (Slice.wave (t • Scalar.basis i) j)) =
      Slice.wave (t • -Scalar.basis i) := by
  funext j
  rw [smul_neg,show Slice.wave (-(t • Scalar.basis i)) = -Slice.wave (t • Scalar.basis i) from rfl,
    Pi.neg_apply,pulse_axis]
  simp only [Slice.high,Slice.expand,Function.comp_apply]
  split <;> simp [reverse_axis]

lemma fixed_constant (c : SU) : rotate (fun _ => c) (1 : Field M) = 1 := by
  funext x
  change c * (1:SU) * c⁻¹ = _
  simp

theorem rotated_zero (c : SU) (s : ℝ) (X : Modes l M) :
    displace l M 1 (offset W s (fun i => high l M (fun _ => c) i (X i))).ofLp =
      rotate (fun _ => c) (displace l M 1 (offset W s X).ofLp) := by
  have e : Previous (l := l) energy (1 : Field (fine l M)) (fun _ => c) :=
    Eventually.of_forall fun _ => energy_rotated _ _
  have k := fun (W' : Form (Slice.bare l M τ energy (rotate (fun _ => c) (1:Field M))
    (rotate (fun _ => c) 1))) => displaced_pair W W' e s X
  change ∀ W' : Form (Slice.bare l M τ energy (rotate (fun _ => c) (1:Field M))
    (rotate (fun _ => c) 1)), displace l M (rotate (fun _ => c) 1)
    (offset W' s (fun i => high l M (fun _ => c) i (X i))).ofLp =
    rotate (fun _ => c) (displace l M 1 (offset W s X).ofLp) at k
  rw [fixed_constant,fixed_constant] at k
  exact k W

theorem reverse_det (k : ℤ) (s t : ℝ) (i : Slot l M) :
    determinant k (shifted W 1 s (t • Scalar.basis i)) =
    determinant k (shifted W 1 s (t • -Scalar.basis i)) := by
  rw [shifted,shifted,← reverse_wave,rotated_zero,determinant_rotated]

end
end YMCS.Torus.Vacuum.Comparison
