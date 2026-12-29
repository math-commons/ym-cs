import LoopTimeChargeRotateCurrent
/-!
# Every positive-time winding norm is the negative limit of a normalized angular response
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

variable (h : G.HasLimit f k S) (a : Winds G f i) (e : Tendsto (lengthOverBeta G) f atTop)
include h a e

theorem current_limit (m : ℕ) (p : 0 < t) :
    Tendsto (responseSample G k m t) f
      (𝓝 (-(m:ℝ) * (⟪windVector A i m,A.flow.T t (windVector A i m)⟫_ℂ).re)) := by
  let w := sampled G k i t (wilsonPoly m) (wilsonPoly m)
  have y : Tendsto (fun j => (m:ℝ)*(w j).re + responseSample G k m t j) f (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((tendsto_const_nhds (x:=Real.exp 4)).div_atTop (Real.tendsto_sqrt_atTop.comp e))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    simpa only [Real.norm_eq_abs,Function.comp_apply,w] using current_error h.grows a k m p
  have z := (Complex.continuous_re.tendsto _).comp
    (polynomial_limit A h i t (wilsonPoly m) (wilsonPoly m))
  rw [neg_mul,← zero_sub]
  exact (y.sub (z.const_mul (m:ℝ))).congr fun j => by simp [w]

theorem fundamental_limit (p : 0 < t) :
    Tendsto (responseSample G k 1 (t+t)) f
      (𝓝 (-‖A.flow.T t (A.M i A.vacuum)‖^2)) := by
  have z := current_limit A h a e 1 (add_pos p p)
  rw [first_vector,A.flow.law,← A.flow.symm] at z
  simpa only [← RCLike.re_to_complex,inner_self_eq_norm_sq,Nat.cast_one,neg_one_mul] using z

end Charge

#print axioms Charge.current_limit
#print axioms Charge.fundamental_limit

end YMCS.Torus.WilsonLoop.Time
