import BeamGrid
/-!
# Curvature integrals and strict positivity in every active channel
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

variable {ι : Type*} {l : Filter ι} {U : ι → FiniteMeasure Band} {μ : FiniteMeasure Band}

variable {t s : ℝ}

variable {r K : ℝ}

def curv (μ : FiniteMeasure Band) (j : ℕ) := stepDrop μ j - stepDrop μ (j+1)
def weight (j : ℕ) (x : Band) : ℝ := (x:ℝ)^(j+1)*(1-(x:ℝ))^2

lemma weight_int (μ : FiniteMeasure Band) (j : ℕ) :
    Integrable (weight j) (μ:Measure Band) :=
  (show Continuous (weight j) by unfold weight; fun_prop).integrable_of_hasCompactSupport
    (.of_compactSpace _)

lemma weight_pos (j : ℕ) (x : Band) : 0 ≤ weight j x :=
  mul_nonneg (pow_nonneg x.2.1 _) (sq_nonneg _)

lemma drops (μ : FiniteMeasure Band) (j : ℕ) :
    stepDrop μ j = ∫ x : Band, (x:ℝ)^(j+1)*(1-(x:ℝ)) ∂(μ:Measure Band) := by
  unfold stepDrop heat
  rw [← integral_sub (kernel_int μ (by positivity)) (kernel_int μ (by positivity))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e (l : ℕ) : (x:ℝ)^((j:ℝ)+(l:ℝ))=(x:ℝ)^(j+l) := by
    rw [← Nat.cast_add,Real.rpow_natCast]
  simpa only [Nat.cast_one,Nat.cast_ofNat] using
    (show (x:ℝ)^((j:ℝ)+(↑(1:ℕ):ℝ))-(x:ℝ)^((j:ℝ)+(↑(2:ℕ):ℝ)) =
      (x:ℝ)^(j+1)*(1-(x:ℝ)) by rw [e,e,pow_succ _ (j+1)]; ring)

lemma curv_eq (μ : FiniteMeasure Band) (j : ℕ) :
    curv μ j = ∫ x, weight j x ∂(μ:Measure Band) := by
  have a (i : ℕ) : Integrable (fun x : Band => (x:ℝ)^(i+1)*(1-(x:ℝ)))
      (μ:Measure Band) :=
    (show Continuous (fun x : Band => (x:ℝ)^(i+1)*(1-(x:ℝ))) by fun_prop
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [curv,drops,drops,← integral_sub (a j) (a _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [weight]
  rw [pow_succ _ (j+1)]
  ring

theorem curv_pos (h : 0 < (μ:Measure Band) active) (j : ℕ) : 0 < curv μ j := by
  rw [curv_eq,integral_pos_iff_support_of_nonneg (weight_pos j) (weight_int μ j)]
  refine h.trans_le (measure_mono fun x hx => ?_)
  exact (mul_pos (pow_pos hx.1 (j+1)) (pow_pos (sub_pos.mpr hx.2) 2)).ne'

theorem Cut.ratio (h : Cut μ r) (j : ℕ) : curv μ (j+1) ≤ r*curv μ j := by
  rw [curv_eq,curv_eq,← integral_const_mul]
  refine integral_mono_ae (weight_int μ _) ((weight_int μ _).const_mul r) ?_
  filter_upwards [h] with x d
  change weight (j+1) x ≤ r*weight j x
  rcases x.2.2.eq_or_lt with a|a
  · simp [weight,a]
  have e := mul_le_mul_of_nonneg_right (d a) (weight_pos j x)
  unfold weight at *
  rw [pow_succ _ (j+1)]
  linarith only [e]

#print axioms Cut.ratio
#print axioms curv_eq
#print axioms curv_pos

end Beam
end YMCS.Torus.WilsonLoop.Time
