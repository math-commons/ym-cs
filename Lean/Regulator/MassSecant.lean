import MassRead
import StripMatrixGrid
import StripStretch
import CellShapePrice
import UncutReference
set_option autoImplicit false
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Torus.Bridge.Chart
open Strip Plane Vacuum.Forest.Coupling Vacuum.Comparison
open YMCS.StripPrice.Cut
noncomputable section
variable {β : ℝ} {r j a b s : ℕ} {N : Shape}

open Vacuum.Forest Real
variable {D H : Shape} {z : Shape → ℝ}

lemma grid_sandwich (W : Boxes (r+1)) {x y t : ℝ}
    (i : 2 ≤ x) (j : 2 ≤ y) (k : 2 ≤ t)
    (u : YMCS.StripPrice.Cut.Mesh (r+1) x) (v : YMCS.StripPrice.Cut.Mesh (r+1) y) (w : YMCS.StripPrice.Cut.Mesh (r+1) t) :
    (x*y*t/8)*(log (W.Z 2 2 2)-7*W.surplus) ≤ log (W.Z x y t) ∧
    log (W.Z x y t) ≤ (x*y*t/8)*log (W.Z 2 2 2) := by
  let T := W.grid
  have a : T.pressure x y t ≤ T.pressure 2 2 2 := by
    calc
      _ ≤ T.pressure 2 y t := T.mono (by norm_num) i (by linarith) (by linarith)
        T.two u v w
      _ = T.pressure y 2 t := T.swap _ _ _ T.two v w
      _ ≤ T.pressure 2 2 t := T.mono (by norm_num) j (by norm_num) (by linarith)
        T.two v T.two w
      _ = T.pressure t 2 2 := T.cycle _ _ _ T.two T.two w
      _ ≤ _ := T.mono (by norm_num) k (by norm_num) (by norm_num)
        T.two w T.two T.two
  have b : T.pressure 2 2 2 - T.pressure x y t ≤ W.surplus-W.surplus/8 :=
    (T.finish i j k u v w).trans (sub_le_sub (mul_le_of_le_one_left T.nn (YMCS.StripPrice.at_most i)) le_rfl)
  have d : 0 < x*y*t := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  change W.P x y t ≤ W.P 2 2 2 at a
  change W.P 2 2 2 - W.P x y t ≤ _ at b
  unfold Boxes.P at a b
  rw [sub_le_comm, le_div_iff₀ d] at b
  rw [div_le_iff₀ d] at a
  constructor <;> linarith only [a,b]

lemma count_three (M : Shape) :
    count M = ((M 2).val:ℝ) * (M 0).val * (M 1).val := by
  simp only [Vacuum.Forest.count,Site,Fintype.card_pi,ZMod.card,Axis,Fin.prod_univ_three,Nat.cast_mul]
  ring

lemma ratio_three (f : Full (r+1) D) (N : Shape) :
    count N / count D = units r (N 2).val*units r (N 0).val*units r (N 1).val/8 := by
  simp only [count_three,f 0,f 1,f 2,units,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

end
end YMCS.Torus.Bridge.Chart
