import LoopTimeChargeGaussian
/-!
# Projected high-mode states and vacuum means vanish even at fixed aspect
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

open Transfer
variable [f.NeBot]
variable (h : G.HasLimit f k S) (a : Winds G f i) (v : Tendsto G.beta f atTop)
include h a v

variable {c : ℝ} (p : 0 < c) (e : ∀ᶠ j in f, c ≤ lengthOverBeta G j)
include p e

theorem projected_modes :
    Tendsto (fun m => Transfer.project A.flow (modeVector A i m)) atTop (𝓝 0) := by
  have z : Tendsto (fun m => ‖Transfer.project A.flow (modeVector A i m)‖^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (gaussian k p)
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (2*k)] with m q
    exact mode_short A h a v q e
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using z.sqrt

theorem small_vacuum :
    Tendsto (fun m => ⟪A.vacuum,modeVector A i m⟫_ℂ) atTop (𝓝 0) := by
  have b : Tendsto (fun m => ⟪Transfer.project A.flow A.vacuum,
      Transfer.project A.flow (modeVector A i m)⟫_ℂ) atTop
      (𝓝 ⟪Transfer.project A.flow A.vacuum,0⟫_ℂ) := tendsto_const_nhds.inner
    (projected_modes A h a v p e)
  simp only [inner_project,project_mem _ (invariant_mem A.flow A.fixed),inner_zero_right] at b
  exact b

end Charge

#print axioms Charge.projected_modes
#print axioms Charge.small_vacuum

end YMCS.Torus.WilsonLoop.Time
