import LoopTimeChargePolyLimit
/-!
# Lower bound on winding states for every common Wilson limit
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

def windVector (i m : ℕ) := vector A i (wilsonPoly m)

def Winds (G : Grid I) (f : Filter I) (i : ℕ) : Prop :=
  ∀ᶠ j in f, G.loops j i = Spatial.winding (G.box j) 1

def lengthOverBeta (G : Grid I) (j : I) : ℝ := (G.box j 1).val / G.beta j

theorem norm_floor [f.NeBot] (h : G.HasLimit f k S) (a : Winds G f i) (m : ℕ) :
    1/((m:ℝ)+1)^2 ≤ ‖windVector A i m‖^2 := by
  have u := (Complex.continuous_re.tendsto _).comp (polynomial_limit A h i 0 (wilsonPoly m) (wilsonPoly m))
  rw [A.flow.start,inner_self_eq_norm_sq_to_K] at u
  change Tendsto _ f (𝓝 (((‖windVector A i m‖:ℂ)^2).re)) at u
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at u
  refine ge_of_tendsto u ?_
  filter_upwards [h.grows.even,h.grows.thermal,a] with j d p w
  have z : G.round j 0 = 0 := by simp [Grid.round]
  simp only [Function.comp_apply,sampled,w,NNReal.coe_zero,z,Int.cast_zero]
  exact winding_floor d p k m _

end Charge

#print axioms Charge.norm_floor

end YMCS.Torus.WilsonLoop.Time
