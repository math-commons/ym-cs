import WOffsetMirror
import WilsonPlaceOpen
/-! Canonical lower corners for translated, mean-normalized square pairs. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}



def unitMean (N : Shape) (β : ℝ) (k a : ℕ) :=
  shapeMean β k (boxSquare N a).toContour

def fieldAt (β : ℝ) (k a : ℕ) (x : Site N) (U : Field N) :=
  (rectangle x 0 1 a a).value U / unitMean N β k a

def positions (β : ℝ) (k a b : ℕ) (x y : Site N) :=
  expectation β k (fun U => fieldAt β k b y U * fieldAt β k a x U)

lemma traced_shift (v x : Site N) (i j : Axis) (a : ℕ) (U : Field N) :
    (rectangle x i j a a).value (Rigid.slide v U) = (rectangle (x+v) i j a a).value U := by
  unfold Contour.value Contour.hol
  rw [translated]
  rfl

lemma reading_cont (x : Site N) (a : ℕ) :
    Continuous (fieldAt β k a x) :=
  (rectangle x 0 1 a a).continuous.div_const _

lemma relocate (x y z : Site N) :
    positions β k a b (x+z) (y+z) = positions β k a b x y := by
  let F := fun U => fieldAt β k b y U * fieldAt β k a x U
  have c : Continuous F := (reading_cont y b).mul (reading_cont x a)
  have w := slide_law β k z c
  simp only [F,fieldAt,traced_shift] at w
  exact w

lemma pinned (x y : Site N) :
    positions β k a b x y = positions β k a b (x-y) 0 := by
  simpa only [← sub_eq_add_neg,sub_self] using (relocate (β:=β) (k:=k) (a:=a)
    (b:=b) x y (-y)).symm

lemma reverse_pair (x y : Site N) :
    positions β k a b x y = positions β k b a y x := by
  unfold positions
  exact congrArg (expectation β k) (funext fun _ => mul_comm _ _)

lemma insert_square (v : Plane.Base N) (u : Stamp N) (a : ℕ) (U : Field N) :
    (insertion (atPlace v a) u).fn U = (rectangle (Plane.join v u) 0 1 a a).value U := by
  rw [← zero_add u,← shifted_value,insertion_zero]
  change (rectangle (Plane.join v 0) 0 1 a a).value (Rigid.slide (Plane.join 0 u) U) = _
  have d : Plane.join v 0 + Plane.join 0 u = Plane.join v u := by
    funext j
    fin_cases j <;> simp [Plane.join]
  rw [traced_shift,d,zero_add]

lemma from_pair (v : Plane.Base N) (u : ℤ) :
    positions β k a b (Plane.join v (u:Stamp N)) 0 =
      across β k (atPlace v a) (boxSquare N b) u := by
  rw [across,placed_mean]
  simp_rw [insert_square]
  let x := Plane.join v (u:Stamp N)
  let F := fun U => (rectangle (0:Site N) 0 1 b b).value U *
    (rectangle x 0 1 a a).value U
  let d := unitMean N β k a * unitMean N β k b
  have w (U : Field N) :
      fieldAt β k b 0 U * fieldAt β k a x U = F U / d := by
    rw [fieldAt,fieldAt,div_mul_div_comm,mul_comm (unitMean N β k b)]
  change positions β k a b x 0 = expectation β k F / d
  simp only [positions,w,expectation,← mul_div_assoc,integral_div]
  ring

#print axioms from_pair
#print axioms pinned

end YMCS.Torus.WilsonLoop.Time.Separation
