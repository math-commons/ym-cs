import LoopTimeTileSchwarz
/-!
# Two exact spectator estimates for a Wilson trace change on any fixed plane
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

variable {x : Site N} {F H : Field N → ℂ} {R : Contour N}
    (d : EvenBox N) (b : 1 ≤ β) (l : ℕ) (u : On k x F) (v : On k x H)
    (wall : On k x R.value)
    (a : Continuous F) (q : Continuous H) (z : ∀ U, ‖H U‖ ≤ 1)
    (y : ∀ U, ‖F U‖^2 ≤ 2 * (1 - (R.value U).re))

include d b u v wall a q z y
theorem weighted :
    ‖expectation β l (fun U => F U * H U)‖^2 ≤
        2 * (1 - (expectation β l R.value).re) ∧
    ‖expectation β l (fun U => (F U)^2 * H U)‖ ≤
        2 * (1 - (expectation β l R.value).re) := by
  let g := fun U => (2:ℂ) * (1 - R.value U)
  have e : expectation β l g = 2 * (1 - expectation β l R.value) := by
    conv_rhs => rw [← unit_mean d b l,minus_mean _ _ continuous_const R.continuous,← Half.factor_out]
  have n : On k x g := by
    intro U V h; unfold g; rw [wall U V h]
  have c : Continuous g := continuous_const.mul (continuous_const.sub R.continuous)
  have j : ∀ U, (↑(‖F U‖^2):ℂ) ≤ g U := by
    intro U
    have r : ((R.value U).re:ℂ) = R.value U := Complex.conj_eq_iff_re.mp (R.real U)
    unfold g
    rw [← r,← sub_nonneg,Complex.nonneg_iff]
    simpa [-Complex.ofReal_pow] using y U
  have t : 2 * (1 - (expectation β l R.value).re) = (expectation β l g).re := by rw [e];simp
  rw [t]
  constructor
  · refine schwarz d b l (fun U V h => congrArg₂ (·*·) (u U V h) (v U V h)) n
      (a.mul q) c (fun U => le_trans ?_ (j U))
    rw [Complex.real_le_real,norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_of_le_one_right (norm_nonneg _) (z U)
  refine dominate d b l (fun U V h => by rw [u U V h,v U V h]) n
    ((a.pow 2).mul q) c (fun U => le_trans ?_ (j U))
  rw [Complex.real_le_real,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (z U)

end Tile

#print axioms Tile.weighted

end YMCS.Torus.WilsonLoop.Time
