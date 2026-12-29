import TileWindow
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open YMCS.TreeQuotient (segment rev)
variable {F : Field M} {i j : Axis} {x : Site M} {n m : ℕ}


/-- The chart constant lives in dimension three. -/
def algebraOp : (Axis → ℝ) →L[ℝ] Block :=
  LinearMap.toContinuousLinearMap {
    toFun := Vacuum.algebra
    map_add' x y := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Vacuum.algebra] <;> ring
    map_smul' t x := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Vacuum.algebra,Complex.real_smul] <;> ring }

def linkPrice := 1+2*‖algebraOp‖

lemma linkPrice_pos : 0 < linkPrice := by unfold linkPrice; positivity

theorem radius {x : Space M} (h : ‖x‖ ≤ a) (i : Site M × Axis) :
    op.d (lift x i) 1 ≤ linkPrice*a := by
  have p := (norm_nonneg _).trans h
  have g := (algebraOp.le_opNorm (x i)).trans
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans h) (norm_nonneg _))
  have e : (Vacuum.line (x i) 1) - (1:SU).val = algebraOp (x i) := by
    change 1 + ((↑(1:ℝ):ℂ) • Vacuum.algebra (x i)) - (1:Block) = Vacuum.algebra _
    rw [Complex.ofReal_one,one_smul,add_sub_cancel_left]
  have v := project_or_straight (Vacuum.line (x i) 1) 1 (lift x i) rfl
  rw [e] at v
  unfold linkPrice
  linarith

end
end YMCS.Torus.Squares
