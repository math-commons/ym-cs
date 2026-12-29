import StripCutWordBandEventL2WilsonDispProfile
/-! The smooth test decreases pointwise to the indicator of the identity. Thus its limiting expectation is exactly the identity atom. -/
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

open scoped Matrix.Norms.L2Operator

lemma trace_rigid (A : SU) (h : halfTrace A = 1) : A = 1 := by
  have e := wilson_norm A
  change ‖A.val-1‖^2 = 2*(1-halfTrace A) at e
  rw [h,sub_self,mul_zero] at e
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e)))

lemma profile_mono (A : SU) : Antitone (fun n => profile n A) := by
  intro i j h
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
      (sub_nonneg.mpr ((le_abs_self _).trans (half_bounds A)))) (by norm_num)

lemma profile_point (A : SU) :
    Tendsto (fun n => profile n A) atTop (𝓝 (({1} : Set SU).indicator (1 : SU → ℝ) A)) := by
  by_cases p : A = 1
  · subst A
    simp [profile,half_one]
  rw [Set.indicator_of_notMem (show A ∉ ({1} : Set SU) from p)]
  have h := lt_of_le_of_ne ((le_abs_self _).trans (half_bounds A)) (mt (trace_rigid A) p)
  have y : Tendsto (fun n : ℕ => (n:ℝ)*(1-halfTrace A)/16) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h)).atTop_div_const (by norm_num)
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp y)

theorem atom (μ : Measure SU) [IsFiniteMeasure μ] :
    Tendsto (response μ) atTop (𝓝 (μ.real {1})) := by
  rw [← integral_indicator_one (measurableSet_singleton (1:SU))]
  exact tendsto_integral_of_dominated_convergence (F:=profile) (fun _ => 1)
    (fun n => (profile_cont n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun A => (Real.norm_of_nonneg (show 0 ≤ profile n A from
      (exp_pos _).le)).trans_le (profile_le n A)) (.of_forall profile_point)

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
