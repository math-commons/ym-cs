import SectorCeiling
import ThinTop
/-!
# All integer partition moments of the signed fixed-torus cutoff
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open CapSignal
variable {l n m r M : ℕ} {C : ℝ} {P : Period → ℝ}
theorem copied_torus (B : Schedule) (p : 0 < M) (n j : ℕ) :
    replicateSides (timeCopies ⟨M,p⟩) (B.mesh j (panel n 1)) =
      B.mesh j (panel n M) := by
  have h : (replicateSides (timeCopies ⟨M,p⟩) (B.mesh j (panel n 1))).sides =
      (B.mesh j (panel n M)).sides := by
    funext i
    apply Subtype.ext
    fin_cases i
    · exact one_mul (B.side j (CapSignal.width n)).val
    · exact one_mul (B.side j (CapSignal.width n)).val
    · change M * (B.side j 1).val = (B.side j M).val
      rw [Schedule.side_exact _ _ one_pos,Schedule.side_exact _ _ p,one_mul]
  exact Mesh.mk.injEq .. |>.mpr ⟨rfl,h,rfl⟩

lemma copied_raw (B : Schedule) (p : 0 < M) (l n j : ℕ) :
    Slab.rawMoment 1 l (B.mesh j (panel n 1)) M =
      exp (B.logs l j (panel n M) - M * B.logs l j (panel n 1)) := by
  rw [Slab.rawMoment,dif_pos p,copied_torus B p]
  rfl

def traceMoment (B : Schedule) (l n M j : ℕ) :=
  CapSignal.part B l n M j / CapSignal.part B l n 1 j ^ M

lemma change_units (R : ℝ) (t : ℝ) (p : 0 < t) (M : ℕ) :
    probMoment (Five.box P (t*R)) (2/t,2/t) M =
      exp (Five.box P R (M*t) 2 2 - M * Five.box P R t 2 2) := by
  simp only [probMoment,logPower,Five.box,one_mul,
    show 2/t*(t*R) = 2*R by field_simp,mul_assoc (M:ℝ) t R]

theorem moment_limit (B : Schedule) (a : Even B.H) (q : 0 < M) (n : ℕ)
    (p : Candidate 1 l P) :
    Tendsto (traceMoment B l n M) atTop
      (𝓝 (exp (Five.box P (scale B n) (M*aspect n) 2 2 -
        M * Five.box P (scale B n) (aspect n) 2 2))) := by
  have x := aspect_pos n
  have w := (raw_moment_limit (u:=(2/aspect n,2/aspect n)) one_pos p
    (mul_pos x (scale_pos B n)) B.pos (by dsimp;positivity) (by dsimp;positivity) q).comp
      (panel_limit B n)
  rw [change_units _ _ x] at w
  have u := ((box_limit B a l (panel n M)).sub
    ((box_limit B a l (panel n 1)).const_mul (M:ℝ))).rexp
  rw [mul_zero,sub_zero,Real.exp_zero] at u
  have v := w.mul u
  rw [mul_one] at v
  apply v.congr'
  filter_upwards [part_positive B a l n M,part_positive B a l n 1] with j h k
  simp only [Function.comp_apply,copied_raw B q,← Real.exp_add]
  convert show exp (CapSignal.logs B l j (panel n M) - M * CapSignal.logs B l j (panel n 1)) =
    traceMoment B l n M j from ?_ using 1
  · congr 1
    ring
  change exp (log (CapSignal.part B l n M j) - M * log (CapSignal.part B l n 1 j)) = _
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log h,Real.exp_log k,traceMoment]

#print axioms copied_torus
#print axioms copied_raw
#print axioms change_units
#print axioms moment_limit

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
