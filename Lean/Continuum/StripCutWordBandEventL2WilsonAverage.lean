import StripCutWordBandEventL2WilsonClasses
/-! Average a bounded observation of the group by conjugation at a single vertex. The averaged function can be evaluated using only the real trace. -/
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

def classMask (x : Plane.Base N) (f : Mask SU) (a : SU) : Mask (Line N) :=
  f.pull (p := fun g => g x * a * (g x)⁻¹) (by fun_prop)

def classMean (x : Plane.Base N) (f : Mask SU) : Mask SU where
  f a := ∫ g, f.f (g x * a * (g x)⁻¹) ∂upright N
  meas := by
    have e : Continuous (fun z : SU × Line N => z.2 x * z.1 * (z.2 x)⁻¹) := by fun_prop
    exact ((f.meas.comp e.measurable).stronglyMeasurable.integral_prod_right' (ν:=upright N)).measurable
  pos _ := integral_nonneg fun _ => f.pos _
  hi a := by
    have y := integral_mono (mask_int (upright N) (classMask x f a))
      (integrable_const (1:ℝ)) (fun g => (classMask x f a).hi g)
    simpa only [classMask,Mask.pull,integral_const,probReal_univ,one_smul] using y

lemma class_invariant (x : Plane.Base N) (f : Mask SU) (a h : SU) :
    (classMean x f).f (h*a*h⁻¹) = (classMean x f).f a := by
  letI := Vacuum.Slice.right_haar
  let k : Line N := fun _ => h
  have e := integral_mul_right_eq_self (μ:=upright N) (classMask x f a).f k
  refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_)) e
  dsimp only [classMask,Mask.pull,Pi.mul_apply,k]
  apply congrArg f.f
  group

lemma class_read (x : Plane.Base N) (f : Mask SU) (a : SU) :
    (classMean x f).f (diagonal (halfTrace a)) = (classMean x f).f a := by
  obtain ⟨h,e⟩ := representative a
  rw [← e,class_invariant]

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
