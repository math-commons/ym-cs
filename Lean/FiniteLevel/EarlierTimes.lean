import EarlyMass
/-!
# Crossing back to times two, four and six
Accuracy at times four, eight and twelve need only be supplemented
by a rough cap at time one.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

variable {Z w : ℕ → ℝ} {d n : ℕ} {a C : ℝ}

lemma four_tail (h : Padded Z w) (z : ThreeNear (fun t => Z (4*t)) d a)
    (v : a ≤ 1/16) : (∑' i, w (i+d)^4) ≤ 16*a := by
  have u : LocalBudget (fun t => Z (4*t)) d a a :=
    ⟨by linarith only [(abs_le.mp z.1).2],by linarith only [(abs_le.mp z.2.1).1],
     by linarith only [(abs_le.mp z.2.2).2],le_rfl,v⟩
  exact u.omitted (sample h (by decide))

lemma two_upper (h : Padded Z w) (z : ThreeNear (fun t => Z (4*t)) d a)
    (v : a ≤ 1/16) (q : 0 < n) (b : Z 1 ≤ C) :
    Z 2 ≤ d+a+1/(n:ℝ)*C+(n:ℝ)^2*(16*a) := by
  have t := restored_tail h q (four_tail h z v)
  have k := restored_top h d
  have y := h.2.2 2 two_pos
  have x := y.summable.sum_add_tsum_nat_add d
  rw [y.tsum_eq] at x
  have r : |Z 4-d| ≤ a := z.1
  linarith only [x,t,k,abs_le.mp r,mul_le_mul_of_nonneg_left b
    (show (0:ℝ) ≤ 1/n by positivity)]

lemma mid_powers (h : Padded Z w) :
    2*Z 4 ≤ Z 2 + Z 6 ∧ 2*Z 6 ≤ Z 4 + Z 8 := by
  have f := sample h (by decide : 0 < 2)
  have g (j : ℕ) (p : 0 < j) : 0 ≤ Z (2*(j+2))-2*Z (2*(j+1))+Z (2*j) :=
    (tsum_nonneg fun i => mul_nonneg (pow_nonneg (f.1 i) j)
      (sq_nonneg _)).trans_eq (curvature_sum f p).tsum_eq
  have u := g 1 one_pos
  have v := g 2 two_pos
  norm_num at u v
  constructor <;> linarith only [u,v]

def earlyCost (a C : ℝ) (n : ℕ) : ℝ := 5*a+1/(n:ℝ)*C+16*(n:ℝ)^2*a

theorem early (h : Padded Z w) (z : ThreeNear (fun t => Z (4*t)) d a)
    (v : a ≤ 1/16) (q : 0 < n) (b : Z 1 ≤ C) :
    ThreeNear (fun t => Z (2*t)) d (earlyCost a C n) := by
  have u := two_upper h z v q b
  have r : |Z 4-d| ≤ a := z.1
  have t : |Z 8-d| ≤ a := z.2.1
  have y := mid_powers h
  have g := (abs_nonneg _).trans r
  have m : 0 ≤ C := (tsum_nonneg h.1).trans ((Stress.padded_linear h).tsum_eq.trans_le b)
  have x : 0 ≤ 1/(n:ℝ)*C := by positivity
  have f : 0 ≤ (n:ℝ)^2*a := by positivity
  unfold ThreeNear earlyCost
  norm_num only [Nat.reduceMul]
  refine ⟨?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [u,abs_le.mp r,abs_le.mp t,y,g,x,f]

end SingleCut

#print axioms SingleCut.four_tail
#print axioms SingleCut.two_upper
#print axioms SingleCut.mid_powers
#print axioms SingleCut.early

end FiveBox
end YMCS.Marked.FiniteLevel
