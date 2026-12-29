import BeamDecay
/-!
# Exponential decay from second differences with no stationary subtraction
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

theorem telescope {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0))
    (q : 0 ≤ r) (b : r < 1) (a : ∀ j, f j - f (j+1) ≤ K*r^j) (n : ℕ) :
    f n ≤ K/(1-r)*r^n := by
  let g (j : ℕ) := f j - K/(1-r)*r^j
  have m : Monotone g := by
    apply monotone_nat_of_le_succ
    intro j
    unfold g
    rw [pow_succ]
    have e := div_mul_cancel₀ K (sub_pos.mpr b).ne'
    linarith only [a j,congrArg (fun x => x*r^j) e]
  have d : Tendsto g atTop (𝓝 0) := by
    simpa [g] using h.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one q b).const_mul
      (K/(1-r)))
  exact sub_nonpos.mp (ge_of_tendsto d ((eventually_ge_atTop n).mono fun _ u => m u))

def stepDrop (μ : FiniteMeasure Band) (j : ℕ) := heat μ (j+1) - heat μ (j+2)

lemma vanishes (μ : FiniteMeasure Band) : Tendsto (stepDrop μ) atTop (𝓝 0) := by
  have y (a : ℝ) : Tendsto (fun i : ℕ => (i:ℝ)+a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  unfold stepDrop
  simpa only [Function.comp_def,sub_self] using
    ((stationary_edge μ).comp (y 1)).sub ((stationary_edge μ).comp (y 2))

theorem curvature (q : 0 ≤ r) (b : r < 1)
    (d : ∀ j, stepDrop μ j - stepDrop μ (j+1) ≤ K*r^j) : Cut μ r :=
  Falls.cut ⟨K/(1-r),Eventually.of_forall (telescope (vanishes μ) q b d)⟩ q

#print axioms telescope
#print axioms vanishes
#print axioms curvature

end Beam
end YMCS.Torus.WilsonLoop.Time
