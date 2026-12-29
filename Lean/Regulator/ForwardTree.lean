import ForwardOutput
import RetainedField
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
open YMCS.TreeQuotient (segment rev)
open ScoreRows.Propagation.Assembly.Moving.Retained
variable (U : Field (fine l M)) (x : Site (fine l M)) (i : Axis)

lemma leg_short (a : Residue l) : (leg a).length ≤ 3*l.val := by
  have h (i : Axis) := YMCS.MeanSeries.axis_length i (a i).val 0 l.val
    (a i).isLt.le (Nat.zero_le _)
  rw [leg,ordered,List.length_append,List.length_append]
  simp only [Pi.zero_apply]
  have := h 0
  have := h 1
  have := h 2
  omega

lemma tree_end :
    (links U).endAt (Cells.start l (parent l M x)) (leg (residue l M x)) = x :=
  endpoint x

lemma jump_end :
    (links U).endAt (Cells.start l (parent l M x)) (jump (residue l M x) i) =
      Cells.start l (parent l M (Torus.step x i)) :=
  (corners x i).symm

lemma jump_value :
    (links U).along (Cells.start l (parent l M x)) (jump (residue l M x) i) =
      spread l (straight l M U) (x,i) := by
  simp only [spread,crossing,jump]
  split
  · rfl
  · rw [Links.along]

lemma tree_edge :
    (links U).along (Cells.start l (parent l M x)) (leg (residue l M x) ++ [(i,false)]) =
      frame l M U x * U (x,i) := by
  rw [Links.join,tree_end,Links.along,Links.along,mul_one]
  rfl

lemma tree_other :
    (links U).along (Cells.start l (parent l M x))
      (jump (residue l M x) i ++ leg (advance (residue l M x) i)) =
    spread l (straight l M U) (x,i) * frame l M U (Torus.step x i) := by
  rw [Links.join,jump_end,jump_value,← residue_next]
  rfl

end
end YMCS.Torus.Vacuum.Forest
