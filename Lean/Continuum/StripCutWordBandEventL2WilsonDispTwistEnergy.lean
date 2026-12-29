import StripCutWordBandEventL2WilsonDispTwistCharge
/-! The two deformed fields together pay at most twelve times the number of edges times the single-step trace deficit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
variable {p : ℕ → Site N × Axis} {V : SU} {x : Site N} {a : Axis}

lemma sum_mark (p : ℕ → Site N × Axis) (m : ℕ) :
    ∑ x, mark p m x ≤ (m:ℝ) := by
  have u : (footprint p m).card ≤ m :=
    (card_image_le).trans_eq (card_range m)
  simp only [mark,← sum_filter]
  rw [show univ.filter (fun x => x ∈ footprint p m) = footprint p m by ext; simp,
    sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast u

lemma sum_step (f : Site N → ℝ) (b : Axis) : ∑ x, f (step x b) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight (Pi.single b 1)) _ _ (fun _ => rfl)

lemma count_penalty (p : ℕ → Site N × Axis) (m : ℕ) (a i j : Axis) :
    ∑ x, penalty p m a i j x ≤ 2*(m:ℝ) := by
  by_cases q : i = a
  · simp only [penalty,if_pos q,sum_add_distrib,sum_step]
    linarith only [sum_mark p m]
  by_cases b : j = a
  · simp only [penalty,if_neg q,if_pos b,sum_add_distrib,sum_step]
    linarith only [sum_mark p m]
  simp only [penalty,if_neg q,if_neg b,sum_const_zero]
  positivity

lemma oriented (U : Field N) :
    Torus.energy U = ∑ i : Axis, ∑ x, (1-faceT U x (i+1) (i+2)) := by
  rw [sum_comm]
  rfl

theorem energy_pair (h : Straight p m a) (V : SU) (U : Field N) :
    Torus.energy (bend p V m U) + Torus.energy (bend p V⁻¹ m U) - 2 * Torus.energy U ≤
      12 * (m:ℝ) * (1-halfTrace V) := by
  have z : 0 ≤ 2 * (1-halfTrace V) := mul_nonneg (by norm_num)
    (sub_nonneg.mpr ((le_abs_self _).trans (half_bounds _)))
  rw [oriented,oriented,oriented,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Axis, 2*(1-halfTrace V)*(2*(m:ℝ)) := by
      refine sum_le_sum fun i _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (count_penalty p m a (i+1) (i+2)) z)
      rw [← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun x _ => ?_
      linarith only [charge h V U x (i+1) (i+2) (by fin_cases i <;> decide)]
    _ = _ := by simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul]; norm_num; ring

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
