import BeamMove
/-!
# Finite-circumference error on the scale of physical dates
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


open scoped ENNReal NNReal BoundedContinuousFunction
variable {n : ℕ} {a : ℝ}

lemma Fits.rate {g : Aux.T n → ℝ} {μ : FiniteMeasure Band} (h : Fits a g μ)
    (v : g (Fin.last n) ≤ 12) (b : 0 < a) (p : 0 < (a*n : ℝ)) (j : Aux.T n) :
    g j ≤ heat μ (a*j.val) + 12*(a*j.val) / (a*n) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ p]
  have q := (h.upper j).trans (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg j.val))
  nlinarith only [mul_le_mul_of_nonneg_left q b.le]

variable {ι : Type*} {l : Filter ι} {m : ι → ℕ} {step : ι → ℝ}
    {U : ι → FiniteMeasure Band} {μ : FiniteMeasure Band}
    {g : ∀ i, Aux.T (m i) → ℝ}

lemma sequence_limit (h : ∀ i, Fits (step i) (g i) (U i)) (v : ∀ i, g i (Fin.last _) ≤ 12)
    (b : ∀ i, 0 < step i) (w : Tendsto (fun i => step i * m i) l atTop)
    (d : Tendsto U l (𝓝 μ)) {t : ℝ} (p : 0 < t)
    (j : ∀ i, Aux.T (m i)) (a : Tendsto (fun i => step i * (j i).val) l (𝓝 t)) :
    Tendsto (fun i => g i (j i)) l (𝓝 (heat μ t)) := by
  have y := moving p d a
  have r := y.add ((a.const_mul 12).div_atTop w)
  rw [add_zero] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' y r
    (Eventually.of_forall fun i => sub_nonneg.mp ((h i).lower _)) ?_
  filter_upwards [w.eventually (eventually_gt_atTop 0)] with i z
  exact (h i).rate (v i) (b i) z _

#print axioms Fits.rate
#print axioms sequence_limit

end Beam
end YMCS.Torus.WilsonLoop.Time
