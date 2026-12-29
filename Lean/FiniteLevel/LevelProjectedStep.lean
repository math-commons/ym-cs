import LevelProjection
/-!
# Passing a real symmetric difference through the remaining Wilson kernels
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


variable {D : Data} {i : ℕ}

/-- Two presentations of the same observed difference. P records the next field
from the common enlarged input and Q performs all remaining integrations. -/
inductive Projected (D : Data) (i : ℕ) (I J : DensitySpace M) : Prop where
  | via {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      {μ : Measure X} {ν : Measure Y} [SFinite μ] [IsProbabilityMeasure ν]
      {g : Guard X Y} {w : X → ℂ} {p c : ℝ}
      (hf : MeasurableSet g.fail)
      (hw : Integrable w μ) (hp : Integrable (g.peak w) μ)
      (hi : Integrable (g.charge w) (μ.prod ν))
      (a : Integrable (g.cap.indicator (Guard.base w)) (μ.prod ν))
      (b : Integrable (g.accept.indicator (Guard.base w)) (μ.prod ν))
      (peak : (∫ x, g.peak w x ∂μ) ≤ p * (∫ x, ‖w x‖ ∂μ))
      (mismatch : ν.real g.fail ≤ c)
      (total : p+c ≤ D.h i)
      (large : (∫ x, ‖w x‖ ∂μ) = D.M i)
      {l : ℕ+} {n : ℕ} {F : ℝ} {N : Shape}
      {Q : Laws N → Laws M} {K L : Laws N}
      (P : Projection (μ.prod ν) (g.cap.indicator (Guard.base w))
        (g.accept.indicator (Guard.base w)) (asDensity K) (asDensity L))
      (route : Channel l n F M N Q) (left : I = asDensity (Q K)) (right : J = asDensity (Q L)) :
      Projected D i I J

theorem Projected.pays (h : Projected D i I J) : ‖I-J‖ ≤ D.h i * D.M i := by
  cases h with
  | @via X Y _ _ μ ν _ _ g w p c hf hw hp hi a b peak mismatch total large
      l n F N Q K L P route left right =>
    rw [left,right]
    refine (route.shrinks K L).trans ((P.pays a b hi (g.symmetric w)).trans ?_)
    rw [g.payment w hf hw hp hi,← large]
    have e : 0 ≤ ∫ x, ‖w x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    exact (add_le_add peak (mul_le_mul_of_nonneg_right mismatch e)).trans
      (by rw [← add_mul];exact mul_le_mul_of_nonneg_right total e)

#print axioms Projected.pays

end YMCS.Level
