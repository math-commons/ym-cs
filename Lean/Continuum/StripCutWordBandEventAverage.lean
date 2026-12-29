import StripCutWordBandEventFrameAt
/-! Haar averaging on the spatial gauge group creates an exactly invariant measurable mask with the same pointwise bounds. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

def FixedMask (N : Shape) (f : Mask (Links N)) :=
  ∀ g : Line N, ∀ x : Links N, f.f (spin N g x) = f.f x

lemma orbit_int (N : Shape) (f : Mask (Links N)) (x : Links N) :
    Integrable (fun g => f.f (spin N g x)) (upright N) := by
  refine (integrable_const (μ:=upright N) (1:ℝ)).mono' ?_ ?_
  · exact (f.meas.comp ((spin_cont N).comp
      (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
  exact .of_forall fun g => (Real.norm_of_nonneg (f.pos _)).trans_le (f.hi _)

def averaged (N : Shape) (f : Mask (Links N)) : Mask (Links N) where
  f x := ∫ g, f.f (spin N g x) ∂upright N
  meas := ((f.meas.comp (spin_cont N).measurable).stronglyMeasurable.integral_prod_left').measurable
  pos x := integral_nonneg fun _ => f.pos _
  hi x := by
    have h := integral_mono (orbit_int N f x) (integrable_const (1:ℝ)) (fun _ => f.hi _)
    simpa using h

lemma averaged_fixed (N : Shape) (f : Mask (Links N)) : FixedMask N (averaged N f) := by
  intro h x
  dsimp only [averaged]
  simp_rw [← spin_mul (N:=N)]
  letI := Vacuum.Slice.right_haar
  exact integral_mul_right_eq_self (μ:=upright N) (fun g => f.f (spin N g x)) h

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
