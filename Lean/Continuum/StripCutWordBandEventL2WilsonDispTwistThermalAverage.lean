import StripCutWordBandEventL2WilsonDispTwistThermalRefresh
/-! An explicit continuous density for the slice pushforward of any continuous real weight. -/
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
namespace Thermal
open Conditional Block Fisher
variable {k : ℤ}

variable {A B l : ℕ}
variable {F : Space A B m l → ℝ}

def avg (F : Space A B m l → ℝ) (X : SliceSpace A B) :=
  ∫ W, F (replace m l X W) ∂prior (Conditional.box A B m l)

lemma avg_cont (c : Continuous F) : Continuous (avg F) := by
  have h := continuous_parametric_integral_of_continuous (μ:=prior (Conditional.box A B m l))
    (f:=fun X W => F (replace m l X W))
    (c.comp (replace_cont A B m l)) (isCompact_univ (X:=Space A B m l))
  rw [Measure.restrict_univ] at h
  exact h

theorem average_read (c : Continuous F) (f : SliceTest A B) :
    (∫ U, f.f (atSlice A B m l U) * F U ∂prior (Conditional.box A B m l)) =
    (∫ U, f.f (atSlice A B m l U) * avg F (atSlice A B m l U)
      ∂prior (Conditional.box A B m l)) := by
  let μ := prior (Conditional.box A B m l)
  let G := fun U => f.f (atSlice A B m l U) * F U
  have i : Integrable G μ := (f.pull (slice_cont A B m l).measurable).int c
  have h := refresh_law A B m l
  have v : Integrable (fun z => G (refresh A B m l z)) (μ.prod μ) :=
    (f.pull ((slice_cont _ _ _ _).comp (refresh_cont A B m l)).measurable).int
      (c.comp (refresh_cont A B m l))
  have e : (∫ z, G (refresh A B m l z) ∂μ.prod μ) = ∫ z, G z ∂μ := by
    have w : AEStronglyMeasurable G (Measure.map (refresh A B m l) (μ.prod μ)) := by
      rw [h.map_eq]
      exact i.aestronglyMeasurable
    rw [← integral_map h.measurable.aemeasurable w,h.map_eq]
  refine e.symm.trans ((integral_prod _ v).trans ?_)
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [G,refresh,replace_read,avg,integral_const_mul]
  rfl

end Thermal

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
