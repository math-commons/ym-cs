import StripCutWordBandEventL2WilsonDispTwistBlockCompensate
/-! Bound the gauge term using positivity only for a spatial marginal. -/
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
namespace Block
variable {k : ℤ}

open Conditional
variable {L : Field N → SU} {p : ℕ → Site N × Axis} {a : Axis}
variable {A B : ℕ} {q : SliceSpace A B → SU} {V : SU}
variable {o : Fin 2} {x : Plane.Base (dim 1 A A)} {u : ℝ}

lemma mean_le (g : 0 ≤ β) (k : ℤ) (m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2)
    (d n : ℕ) : readProfile β k (loopAt A m l x o d) n 1 ≤ 1 := by
  letI := law_probability g k A A m l
  let μ := (law β k A A m l).map (basedStrip x o d)
  letI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (based_cont x o d).measurable.aemeasurable
  rw [loopAt,← rotated_value g k m l (based_cont x o d),movedMean]
  simp only [one_mul]
  have e := integral_mono (profile_int μ n) (integrable_const (1:ℝ)) (profile_le n)
  rwa [integral_const,probReal_univ,one_smul] at e

lemma account (g : 0 ≤ β) (k : ℤ) (m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2)
    (d n : ℕ) (V : SU) :
    variation β k (rail A m l x o) d (loopAt A m l x o d) n V ≤ 2*priceAt β d V +
      defect β k (rail A m l x o) d (loopAt A m l x o d) n V := by
  rw [split_int _ _ _ _ (loopAt_cont _ _ _ _ _ _)]
  have e : 0 ≤ 2*(1-exp (-priceAt β d V)) :=
    mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (priceAt_nn g d V))))
  refine add_le_add ?_ le_rfl
  linarith only [mul_le_mul_of_nonneg_left (mean_le g k m l x o d n) e,
      Real.add_one_le_exp (-priceAt β d V)]

end Block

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
