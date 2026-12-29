import WeavePaint
import WatchAverage
/-!
# Block domination survives integration of the spatial links
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {T A : X → Mat I}

lemma integrate (t : Continuous T) (a : Continuous A) (c : ∀ x, Covers (T x) (A x)) :
    Covers (∫ x, T x ∂μ) (∫ x, A x ∂μ) := by
  intro U V
  let B (x : X) := Uᴴ * A x * V
  have b : Continuous B := (continuous_const.matrix_mul a).matrix_mul continuous_const
  have d := average_pos μ
    ((((continuous_const.matrix_mul t).matrix_mul continuous_const).add
      ((continuous_const.matrix_mul t).matrix_mul continuous_const)).sub
      (b.add b.matrix_conjTranspose))
    (fun x => nonneg_iff_posSemidef.mp (sub_nonneg.mpr (c x U V)))
  simp only [Pi.sub_apply,Pi.add_apply] at d
  rw [integral_sub,integral_add,integral_add] at d
  · rw [Strip.mean_sandwich (intm μ t),Strip.mean_sandwich (intm μ t),
      Strip.mean_adj (intm μ b) (intm μ b.matrix_conjTranspose)] at d
    unfold B at d
    rw [Strip.mean_sandwich (intm μ a)] at d
    exact sub_nonneg.mp (nonneg_iff_posSemidef.mpr d)
  all_goals
    apply intm
    fun_prop

lemma painted (t : Continuous T) (p : ∀ x, (T x).PosSemidef) {f : X → ℂ}
    (a : Continuous f) (b : ∀ x, ‖f x‖ ≤ 1) :
    Covers (∫ x, T x ∂μ) (∫ x, f x • T x ∂μ) :=
  integrate μ t (a.smul t) (fun x => paint (p x) (b x))

#print axioms integrate
#print axioms painted

end Track
end YMCS.Torus.WilsonLoop.Time
