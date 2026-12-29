import AdmissibleGap
import ThinScalar
/-!
# Two signed time lengths on a canonical family of even thin squares
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight

namespace CapSignal
variable {l n m r : ℕ} {c : Free.Span} {C : ℝ} {P : Period → ℝ}


def aspect (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def width (n : ℕ) : ℕ := 2*(n+1)
def scale (B : Schedule) (n : ℕ) := ((n:ℝ)+1)*B.R

lemma aspect_pos (n : ℕ) : 0 < aspect n := by unfold aspect; positivity

lemma aspect_zero : Tendsto aspect atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall aspect_pos⟩

lemma scale_pos (B : Schedule) (n : ℕ) : 0 < scale B n :=
  mul_pos (by positivity) B.pos

def panel (n i : ℕ) : Shape3 := (i,width n,width n)

lemma times (B : Schedule) (n : ℕ) : aspect n * scale B n = B.R := by
  unfold aspect scale
  field_simp

lemma across (B : Schedule) (n : ℕ) :
    2 / aspect n * (aspect n * scale B n) = (width n:ℝ) * B.R := by
  rw [times]
  unfold aspect width
  push_cast
  rw [div_div_eq_mul_div,div_one]

theorem panel_limit (B : Schedule) (n : ℕ) :
    Tendsto (fun j => B.mesh j (panel n 1)) atTop (Thin.meshes B.R (scale B n) (aspect n)) := by
  apply tendsto_comap_iff.mpr
  have h (j : ℕ) : lengths (B.mesh j (panel n 1)) =
      ObservationGrid.cell (aspect n * scale B n)
        (2 / aspect n * (aspect n * scale B n)) (2 / aspect n * (aspect n * scale B n)) := by
    rw [across,times]
    have v : 0 < width n := by unfold width; omega
    have u := B.side_length j (show 0 < 1 by decide)
    rw [Nat.cast_one,one_mul] at u
    funext i
    fin_cases i
    · exact B.side_length j v
    · exact B.side_length j v
    · exact u
  have w := tendsto_const_nhds (x:=ObservationGrid.cell (aspect n * scale B n)
    (2 / aspect n * (aspect n * scale B n)) (2 / aspect n * (aspect n * scale B n))) (f:=atTop (α:=ℕ))
  exact B.spacing_zero.prodMk_nhds (w.congr' (Eventually.of_forall fun j => (h j).symm))

theorem panel_copy (B : Schedule) (n j : ℕ) :
    replicateSides (timeCopies ⟨2,by decide⟩) (B.mesh j (panel n 1)) =
      B.mesh j (panel n 2) := by
  have h : (replicateSides (timeCopies ⟨2,by decide⟩) (B.mesh j (panel n 1))).sides =
      (B.mesh j (panel n 2)).sides := by
    funext i
    apply Subtype.ext
    fin_cases i
    · exact one_mul (B.side j (width n)).val
    · exact one_mul (B.side j (width n)).val
    · change 2 * (B.side j 1).val = (B.side j 2).val
      rw [Schedule.side_exact _ _ one_pos,Schedule.side_exact _ _ two_pos,one_mul]
  exact Mesh.mk.injEq .. |>.mpr ⟨rfl,h,rfl⟩

theorem panel_raw (B : Schedule) (l n j : ℕ) :
    Thin.raw 1 l (B.mesh j (panel n 1)) =
      exp (2 * B.logs l j (panel n 1) - B.logs l j (panel n 2)) := by
  rw [Thin.raw,Slab.rawMoment,dif_pos (by decide : 0 < 2),panel_copy,
    Nat.cast_ofNat,← Real.exp_neg,neg_sub]
  rfl

#print axioms aspect_zero
#print axioms scale_pos
#print axioms panel_limit
#print axioms panel_copy
#print axioms panel_raw

end CapSignal
end FiveBox
end YMCS.Marked.FiniteLevel
