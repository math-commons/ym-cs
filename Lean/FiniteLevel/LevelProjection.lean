import LevelSelector
/-!
# A single backward probe controls the variation after integration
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

open YMCS.Contour
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {I J : DensitySpace M} {u v : X → ℂ}


/-- The same backward test is used for both input weights. -/
def Projection (μ : Measure X) (u v : X → ℂ) (I J : DensitySpace M) :=
  ∀ p : UnitProbe (Field M), ∃ b : UnitProbe X,
    readout I p = ∫ x, u x * b.f x ∂μ ∧
    readout J p = ∫ x, v x * b.f x ∂μ

theorem Projection.direct (P : X → Field M) (m : Measurable P)
    (a : ∀ p : UnitProbe (Field M), readout I p = ∫ x, u x * p.f (P x) ∂μ)
    (b : ∀ p : UnitProbe (Field M), readout J p = ∫ x, v x * p.f (P x) ∂μ) :
    Projection μ u v I J :=
  fun p => ⟨⟨fun x => p.f (P x),p.measurable.comp m,fun _ => p.bounded _⟩,a p,b p⟩

theorem Projection.pays (h : Projection μ u v I J) (a : Integrable u μ) (b : Integrable v μ)
    {g : X → ℝ} (c : Integrable g μ) (z : ∀ x, ‖u x - v x‖ ≤ g x) :
    ‖I-J‖ ≤ ∫ x, g x ∂μ := by
  obtain ⟨p,f,e⟩ := h (selector (I-J))
  have u' := a.mul_bdd p.measurable.aestronglyMeasurable (ae_of_all _ p.bounded)
  have v' := b.mul_bdd p.measurable.aestronglyMeasurable (ae_of_all _ p.bounded)
  rw [← recovers (I-J),readout_sub,f,e,← integral_sub u' v']
  refine norm_integral_le_of_norm_le c (ae_of_all _ fun x => ?_)
  rw [← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (p.bounded x)).trans (z x)

#print axioms Projection.direct
#print axioms Projection.pays

end YMCS.Level
