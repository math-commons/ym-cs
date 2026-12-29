import LevelSource
/-!
# A measurable unit probe that recovers the signed variation norm
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}


structure UnitProbe (X : Type) [MeasurableSpace X] where
  f : X → ℂ
  measurable : Measurable f
  bounded : ∀ x, ‖f x‖ ≤ 1

def direction (z : ℂ) := conj z / ↑‖z‖

theorem correct (z : ℂ) : z * direction z = ↑‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  have e : (‖z‖:ℂ) ≠ 0 := by simp [h]
  rw [direction,← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,pow_two,mul_div_cancel_right₀ _ e]

theorem unit_direction (z : ℂ) : ‖direction z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h,direction]
  rw [direction,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

def readout (I : DensitySpace M) (p : UnitProbe (Field M)) :=
  ∫ x, I x * p.f x ∂prior M

def selector (I : DensitySpace M) : UnitProbe (Field M) where
  f x := direction (I x)
  measurable := by
    have h := (Lp.stronglyMeasurable I).measurable
    unfold direction
    fun_prop
  bounded _ := unit_direction _

theorem recovers (I : DensitySpace M) : ‖readout I (selector I)‖ = ‖I‖ := by
  simp only [readout,selector,correct,integral_complex_ofReal,Complex.norm_real]
  rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _),L1.norm_eq_integral_norm]

theorem unit_int (I : DensitySpace M) (p : UnitProbe (Field M)) :
    Integrable (fun x => I x * p.f x) (prior M) :=
  (L1.integrable_coeFn I).mul_bdd p.measurable.aestronglyMeasurable (ae_of_all _ p.bounded)

theorem readout_sub (I J : DensitySpace M) (p : UnitProbe (Field M)) :
    readout (I-J) p = readout I p - readout J p := by
  unfold readout
  rw [← integral_sub (unit_int I p) (unit_int J p)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub I J] with x h
  simp only [h,Pi.sub_apply,sub_mul]

#print axioms correct
#print axioms unit_direction
#print axioms recovers
#print axioms unit_int
#print axioms readout_sub

end YMCS.Level
