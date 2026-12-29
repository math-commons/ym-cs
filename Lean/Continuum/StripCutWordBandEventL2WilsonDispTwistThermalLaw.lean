import StripCutWordBandEventL2WilsonDispTwistThermalRead
/-! A positive full-field representative constant off the chosen spatial layer. -/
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
open Matrix
open scoped Matrix.Norms.Operator
attribute [local instance] YMCS.Torus.Bridge.Strip.mENorm
variable [Fintype I] {O : Bridge.Open (SliceSpace A B) (Line (dim 1 A B)) J (upright (dim 1 A B))}
  (T : Gate O I)

lemma haar_eval {f : Layer A B → ℝ} (c : Measurable f) (m l : ℕ) :
    (∫ U, f (locate A B m l U) ∂prior (Conditional.box A B m l)) = ∫ z, f z ∂initial A B := by
  have h := locate_law A B m l
  have a := integral_map (μ:=prior (Conditional.box A B m l)) h.measurable.aemeasurable
    c.aestronglyMeasurable
  rw [h.map_eq] at a
  exact a.symm

lemma good (e : Encodes T β k j) (g : 0 ≤ β) (m l : ℕ) :
    DensityOK (lift T m l) := by
  refine ⟨(lift_cont _ _ _).measurable,fun _ => patch_nn _ _ _,?_⟩
  have t : Measurable (sliceDensity T m l) := (patch_cont T _).measurable
  exact (haar_eval t m l).trans (patch_mass T _ (normalized T e g _))

theorem exact_mask (e : Encodes T β k j) (f : SliceTest A B) (m l : ℕ) :
    (∫ U, f.f (atSlice A B m l U)*lift T m l U ∂prior (Conditional.box A B m l)) =
      approxMark β k j f m l := by
  have t : Measurable (fun z : Layer A B => f.f (z.1 0) * sliceDensity T m l z) :=
    (f.meas.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
      (patch_cont T _).measurable
  exact (haar_eval t m l).trans (evaluates T e f m l)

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
