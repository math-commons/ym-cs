import LoopTimeChargeRowSample
/-!
# Pass the row with arbitrary spectator characters to the common limit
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

theorem row_limit (h : G.Grows f) (l : Tendsto (lengthOverBeta G) f atTop)
    {w : Tape ℝ} (b : ∀ u ∈ w, u.1 ≠ 0) {c : ℂ}
    (z : Tendsto (spinSample G k m w) f (𝓝 c)) :
    Tendsto (rowSample G k m w) f (𝓝 (-(m:ℝ) * c.re)) := by
  have y : Tendsto (fun j => (m:ℝ)*(spinSample G k m w j).re + rowSample G k m w j)
      f (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((tendsto_const_nhds (x:=Real.exp 4)).div_atTop
      (Real.tendsto_sqrt_atTop.comp l)) (Eventually.of_forall fun _ => norm_nonneg _) ?_
    simpa only [Real.norm_eq_abs,Function.comp_apply] using row_error h k m b
  rw [neg_mul,← zero_sub]
  exact (y.sub (((Complex.continuous_re.tendsto _).comp z).const_mul (m:ℝ))).congr
    fun j => by simp

end Charge

#print axioms Charge.row_limit

end YMCS.Torus.WilsonLoop.Time
