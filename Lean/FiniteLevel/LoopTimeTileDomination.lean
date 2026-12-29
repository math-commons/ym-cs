import LoopTimeTilePhysical
import LoopTimeEdge
/-!
# A one-plane complex observable dominated by a positive envelope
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
    (a : Continuous F) (q : Continuous G) (y : ∀ U, (‖F U‖:ℂ) ≤ G U)
include d b u v a q y

lemma real_le :
    (expectation β l F).re ≤ (expectation β l G).re := by
  let W := fun U => ((F U).re:ℂ)
  let V := fun U => ((F U).im:ℂ)
  have s : Continuous W := Complex.continuous_ofReal.comp (Complex.continuous_re.comp a)
  have t : Continuous V := Complex.continuous_ofReal.comp (Complex.continuous_im.comp a)
  have e : expectation β l W ≤ expectation β l G :=
    mono d b l (fun U B h => by unfold W;rw [u U B h]) v s q
      (fun U => le_trans (Complex.real_le_real.mpr (Complex.re_le_norm _)) (y U))
  have z : expectation β l V ≤ expectation β l G :=
    mono d b l (fun U B h => by unfold V;rw [u U B h]) v t q
      (fun U => le_trans (Complex.real_le_real.mpr (Complex.im_le_norm _)) (y U))
  have h := positive d b l v q
    (fun U => le_trans (Complex.nonneg_iff.mpr ⟨norm_nonneg _,rfl⟩) (y U))
  have w : expectation β l F = expectation β l W + Complex.I * expectation β l V := by
    erw [← Half.factor_out,plus_mean _ _ s ((continuous_const (y:=Complex.I)).mul t)]
    exact congrArg _ (funext fun U => (by unfold W V;rw [Pi.mul_apply,mul_comm,Complex.re_add_im]))
  rw [w,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul]
  have j := Complex.nonneg_iff.mp (sub_nonneg.mpr z)
  have g := (Complex.nonneg_iff.mp h).2
  have r := (Complex.nonneg_iff.mp (sub_nonneg.mpr e)).1
  rw [Complex.sub_re] at r
  rw [Complex.sub_im,g] at j
  linarith [j.2]


theorem dominate :
    ‖expectation β l F‖ ≤ (expectation β l G).re := by
  let z := expectation β l F
  by_cases e : z = 0
  · have h := positive d b l v q
      (fun U => le_trans (Complex.nonneg_iff.mpr ⟨norm_nonneg _,rfl⟩) (y U))
    rw [show expectation β l F = 0 from e,norm_zero]
    exact (Complex.nonneg_iff.mp h).1
  let c := conj z / (‖z‖ : ℂ)
  have p : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr e
  have j : ‖c‖ = 1 := by
    simp only [c,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self p]
  have m : c * z = (‖z‖:ℂ) := by
    unfold c
    rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj',
      sq,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr p)]
  have w : On k x (fun U => c * F U) := fun X Y e => congrArg (c*·) (u X Y e)
  have g := real_le d b l w v (continuous_const.mul a) q
    (fun U => by rw [norm_mul,j,one_mul];exact y U)
  rw [Half.factor_out,show c * expectation β l F = _ from m,Complex.ofReal_re] at g
  exact g

end Tile

#print axioms Tile.real_le
#print axioms Tile.dominate

end YMCS.Torus.WilsonLoop.Time
