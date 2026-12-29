import MeshShift
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.ValMinAbs

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

variable {r : Mode M}

open Real
def spacing (M : Shape) (k : Axis) := 2*π/(M k).val

lemma spacing_pos (M : Shape) (k : Axis) : 0 < spacing M k := by
  unfold spacing
  positivity

def tick (M : Shape) (k : Axis) : Mode M :=
  ZMod.stdAddChar.compAddMonoidHom (Pi.evalAddMonoidHom (fun i => ZMod (M i).val) k)

lemma tick_at (M : Shape) (k : Axis) (x : Site M) (d : ℤ) (e : (d : ZMod (M k).val) = x k) :
    tick M k x = Complex.exp (Complex.I * ↑(spacing M k * (d:ℝ))) := by
  change ZMod.stdAddChar (x k) = _
  rw [← e,ZMod.stdAddChar_coe,spacing]
  push_cast
  congr 1
  ring

lemma tick_one (M : Shape) (k : Axis) :
    tick M k (Prediction.d M k) = Complex.exp ((spacing M k : ℂ)*Complex.I) := by
  rw [tick_at M k _ 1 (by simp [Prediction.d])]
  simp [mul_comm]

lemma tick_other (M : Shape) {k j : Axis} (e : k ≠ j) :
    tick M k (Prediction.d M j) = 1 := by
  change ZMod.stdAddChar ((Pi.single j (1:ZMod (M j).val) : Site M) k) = _
  rw [Pi.single_eq_of_ne e,AddChar.map_zero_eq_one]

theorem on_mesh (M : Shape) (k : Axis) (n : ℕ) (e : n * spacing M k ≤ 1) :
    Along (n • tick M k) k ((n:ℂ)*spacing M k) := by
  intro j
  simp only [momenta,freq,AddChar.nsmul_apply,eps]
  split
  · rename_i h
    subst j
    have a : 0 ≤ (n:ℝ)*spacing M k :=
      mul_nonneg (Nat.cast_nonneg _) (spacing_pos M k).le
    rw [tick_one,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,Complex.arg_exp_mul_I,(toIocMod_eq_self _).mpr]
    exact ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩
  · rename_i h
    simp [tick_other M h]

theorem short_tick (M : Shape) (k : Axis) (x : Site M) :
    |spacing M k * ((x k).valMinAbs:ℝ)| ≤ π := by
  have p := ZMod.natAbs_valMinAbs_le (x k)
  have l : 2 * (x k).valMinAbs.natAbs ≤ (M k).val := by omega
  have y : 2 * |((x k).valMinAbs:ℝ)| ≤ ((M k).val:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast l
  rw [abs_mul,abs_of_pos (spacing_pos M k),spacing,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left y pi_pos.le]
end
end YMCS.Torus.Schur.Window
