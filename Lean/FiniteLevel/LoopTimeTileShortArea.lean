import LoopTimeTileAcross
/-!
# Long-volume history comparisons from a single short-box rectangle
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

variable {F : Plane.Links N → ℂ}
lemma lag_defect (d : EvenBox N) (b : 1 ≤ β) (l : ℕ) (u : Continuous F)
    {R : Spatial N} (q : ∀ U, ‖F (slice 0 U)‖^2 ≤ 2 * (1 - (R.value U).re)) :
    lag β l F 0 ≤ 2 * (1 - (expectation β l R.value).re) := by
  let f := fun U : Field N => conj (F (slice 0 U)) * F (slice 0 U)
  let g := fun U => (2:ℂ) * (1 - R.value U)
  have e : expectation β l g = 2 * (1 - expectation β l R.value) := by
    conv_rhs => rw [← unit_mean d b l,minus_mean _ _ continuous_const R.continuous,← Half.factor_out]
  have n : On 2 (0:Site N) g := by
    intro U V h; unfold g; rw [spatial R U V h]
  have w : On 2 (0:Site N) f := by
    intro U V h
    have z : slice 0 U = slice 0 V := by
      funext a
      exact h _ _ rfl ((by decide : ∀ j : Fin 2, j.castSucc ≠ 2) a.2)
    unfold f;rw [z]
  have c : Continuous g := continuous_const.mul (continuous_const.sub R.continuous)
  have a : Continuous f :=
    (Complex.continuous_conj.comp (u.comp (slice_cont _))).mul (u.comp (slice_cont _))
  have j : ∀ U, f U ≤ g U := by
    intro U
    have r : ((R.value U).re:ℂ) = R.value U := Complex.conj_eq_iff_re.mp (R.real U)
    unfold f g
    rw [mul_comm (conj _),Complex.mul_conj',← r,← sub_nonneg,Complex.nonneg_iff]
    simpa [← Complex.ofReal_pow] using q U
  have h := (Complex.nonneg_iff.mp (sub_nonneg.mpr (mono d b l w n a c j))).1
  rw [Complex.sub_re,e] at h
  simpa [lag,f] using sub_nonneg.mp h


open Vacuum.Forest LocalDet Near YMCS.Marked.FiniteLevel.Flow

theorem lag_area (d : Halving.ready N β) {D : ℝ} (g : Prices 1 D) (l : ℕ)
    (u : Continuous F) {x : Plane.Base N} (p : n ≤ (N 0).val) (h : m ≤ (N 1).val)
    (q : ∀ U, ‖F (slice 0 U)‖^2 ≤ 2 * (1 - ((Spatial.box x n m).value U).re)) :
    lag β l F 0 ≤ 64 * Real.exp (Mirror.fee l D) * ((n:ℝ)*m / β) := by
  refine (lag_defect d.1 (by have := d.2.1;linarith) l u q).trans ?_
  have y := area d.1 d.2.1 g (Mirror.fund g (l:ℤ) d.2.2)
    (by decide : (0:Axis) ≠ 1) (Plane.join x 0) n m p h
  exact (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Tile

#print axioms Tile.lag_defect
#print axioms Tile.lag_area

end YMCS.Torus.WilsonLoop.Time
