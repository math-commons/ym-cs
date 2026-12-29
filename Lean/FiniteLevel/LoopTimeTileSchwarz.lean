import LoopTimeTileDomination
/-!
# Plane Schwarz inequality for arbitrary bounded coplanar test functions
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

variable {x : Site N} {F G : Field N → ℂ}
    (d : EvenBox N) (b : 1 ≤ β) (l : ℕ) (u : On k x F) (v : On k x G)
    (a : Continuous F) (q : Continuous G)
include d b u v a q

theorem schwarz (y : ∀ U, (↑(‖F U‖^2) : ℂ) ≤ G U) :
    ‖expectation β l F‖^2 ≤ (expectation β l G).re := by
  let t := ‖expectation β l F‖
  let h := fun U => ((2*t:ℝ):ℂ) * F U
  let r := fun U => G U + (↑(t^2):ℂ)
  have z : On k x h := fun X Y p => congrArg (((2*t:ℝ):ℂ) * ·) (u X Y p)
  have w : On k x r := fun X Y p => congrArg (· + (↑(t^2):ℂ)) (v X Y p)
  have j : ∀ U, (‖h U‖:ℂ) ≤ r U := by
    intro U
    refine le_trans ?_ (add_le_add_left (y U) (↑(t^2):ℂ))
    rw [← Complex.ofReal_add,Complex.real_le_real]
    unfold h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by unfold t;positivity : 0 ≤ 2*t)]
    nlinarith [sq_nonneg (t-‖F U‖)]
  have g := dominate d b l z w (continuous_const.mul a) (q.add continuous_const) j
  have p : expectation β l (fun _ : Field N => (↑(t^2):ℂ)) = (↑(t^2):ℂ) := by
    simpa only [mul_one,unit_mean d b l] using Half.factor_out β (l:ℤ)
      (fun _ : Field N => 1) (↑(t^2):ℂ)
  unfold h r at g
  rw [Half.factor_out,← plus_mean _ _ q continuous_const,p,Complex.add_re,Complex.ofReal_re,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by unfold t;positivity : 0 ≤ 2*t)] at g
  unfold t at g
  nlinarith

end Tile

#print axioms Tile.schwarz

end YMCS.Torus.WilsonLoop.Time
