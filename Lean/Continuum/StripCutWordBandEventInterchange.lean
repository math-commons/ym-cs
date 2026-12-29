import StripCutWordBandEventAverage
/-! Haar averaging commutes with evaluation against an integrable signed weight. The weight can have either sign. -/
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

variable {proj : Y → Links N} {w : Y → ℝ} {μ : Measure Y} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma joint (e : Measurable proj) (p : Integrable w μ) (f : Mask (Links N)) :
    Integrable (Function.uncurry fun y g => f.f (spin N g (proj y))*w y)
      (μ.prod (upright N)) := by
  have b : Measurable (fun z : Y × Line N => (z.2,proj z.1)) :=
    measurable_snd.prodMk (e.comp measurable_fst)
  have a := (f.meas.comp (spin_cont N).measurable).comp b
  exact (p.comp_fst (upright N)).bdd_smul 1 a.aestronglyMeasurable
    (.of_forall fun z => (Real.norm_of_nonneg (f.pos _)).trans_le (f.hi _))

theorem swap_orbit (e : Measurable proj) (p : Integrable w μ) (f : Mask (Links N)) :
    against μ proj w (averaged N f) =
      ∫ g, against μ proj w (moved N g f) ∂upright N := by
  change (∫ y, (∫ g, f.f (spin N g (proj y)) ∂upright N) * w y ∂μ) =
    ∫ g, ∫ y, f.f (spin N g (proj y))*w y ∂μ ∂upright N
  simp_rw [← integral_mul_const]
  exact integral_integral_swap (joint e p f)

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
