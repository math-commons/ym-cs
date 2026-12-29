import RectGrid
import RepeatPower
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
/-- The adjoint on the left is the fixed free operator. Its
determinant contributes one field-independent factor per box.
In particular the determinant on the right retains its phase. -/
def mixed (U : Field M) := 1 - (WilsonFree.free M)ᴴ * scale U

set_option maxHeartbeats 520000 in
lemma mixed_small (h : Close width U) : ‖mixed U‖ ≤ ratio := by
  have v : ‖scale U - WilsonFree.free M‖ ≤ 1/500 := by
    rw [scale,WilsonFree.free,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    linarith only [perturb_small h]
  have d := SpectralGap.dirac (WilsonFree.free M) (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)
    (bounded M) WilsonFree.lower
  have ns : ‖(WilsonFree.free M)ᴴ‖ = ‖WilsonFree.free M‖ := norm_star _
  have y := (norm_mul_le (WilsonFree.free M)ᴴ (scale U - WilsonFree.free M)).trans
    (mul_le_mul (ns.le.trans (bounded M)) v (norm_nonneg _) zero_le_one)
  rw [show mixed U = 1 - (WilsonFree.free M)ᴴ * WilsonFree.free M -
      (WilsonFree.free M)ᴴ * (scale U - WilsonFree.free M) by
    rw [mixed,mul_sub]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add d y).trans (by unfold ratio; norm_num))

variable {v : State M → ℂ} {w : State N → ℂ}

lemma Related.mixedStep (a : Same x y U V) (h : Related x y (n+2) v w) :
    Related x y n (mixed U *ᵥ v) (mixed V *ᵥ w) := by
  simp only [mixed,scale,WilsonFree.free,sub_mulVec,one_mulVec,← mulVec_mulVec,conjTranspose_smul,
    star_trivial,smul_mulVec]
  have o : Same x y (1:Field M) (1:Field N) := fun _ _ => rfl
  exact (h.mono (by omega : n ≤ n+2)).sub
    ((((h.direct a).smul (1/5)).adj o).smul (1/5))

theorem Related.mixedPowers (a : Same x y U V) (h : Related x y (2*n) v w) :
    Related x y 0 (mixed U^n *ᵥ v) (mixed V^n *ᵥ w) := by
  induction n generalizing v w with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.mul_succ] at h
    rw [pow_succ,pow_succ,← mulVec_mulVec,← mulVec_mulVec]
    exact ih (h.mixedStep a)

theorem mixed_diagonal (a : Same x y U V) (b : Tall (2*n+1) M) (c : Tall (2*n+1) N)
    (i : Internal) :
    (mixed U^n) (x,i) (x,i) = (mixed V^n) (y,i) (y,i) := by
  have z := (delta x y b c i).mixedPowers a (0:Offset) (by intro j; simp) i
  simpa [turn_zero,at_zero,Matrix.mulVec_single] using z

end Repeated

end
end YMCS.Torus.Vacuum.Forest
