import GibbsStationary
import HeatGeometry
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Conditioning Function
variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}

/-- On the physical box, replacing a single site. -/
def Lip (R : ℝ) (h : (I → E) → ℝ) (a : I → ℝ) : Prop :=
  ∀ x ∈ box I R, ∀ i, ∀ z ∈ closedBall (0:E) R,
    |h (update x i z)-h x| ≤ a i*dist z (x i)

/-- Only increments at distinct sites appear here. -/
def Mixed (R : ℝ) (P : (I → E) → ℝ) (H : I → I → ℝ) : Prop :=
  ∀ x ∈ box I R, ∀ i j, i ≠ j → ∀ z ∈ closedBall (0:E) R, ∀ w ∈ closedBall (0:E) R,
    |(P (update (update x j w) i z)-P (update x i z)) - (P (update x j w)-P x)| ≤
      H i j * dist z (x i) * dist w (x j)

lemma Lip.two (l : Lip R h a) {x : I → E} (hx : x ∈ box I R) (i : I)
    {z w : E} (hz : z ∈ closedBall (0:E) R) (hw : w ∈ closedBall (0:E) R) :
    |h (update x i z) - h (update x i w)| ≤ a i * dist z w := by
  simpa only [update_idem,update_self] using l _ (inside hx i hw) i z hz

lemma Mixed.two (q : Mixed R P H) {x : I → E} (hx : x ∈ box I R) {i j : I} (n : i ≠ j)
    {w : E} (hw : w ∈ closedBall (0:E) R)
    {u v : E} (hu : u ∈ closedBall (0:E) R) (hv : v ∈ closedBall (0:E) R) :
    |(sectionAt P i (update x j w) u-sectionAt P i x u) -
      (sectionAt P i (update x j w) v-sectionAt P i x v)| ≤
      H i j * dist w (x j) * dist u v := by
  have a := q _ (inside hx i hv) i j n u hu w hw
  rw [update_comm (β := fun _ => E) n v w x,update_idem,update_idem,update_self,update_of_ne n.symm] at a
  unfold sectionAt
  exact a.trans_eq (by ring)

variable [Fintype I] [InnerProductSpace ℝ E] {A : Cover I J N}

/-- Local data for the real log tilt on this one box. -/
structure Tame (A : Cover I J N) (b R : ℝ) (P : (I → E) → ℝ) (H : I → I → ℝ) : Prop where
  cont : Continuous P
  pos : ∀ i j, 0 ≤ H i j
  row : ∀ i, ∑ j, exp (b*A.d i j)*H i j ≤ 1/1024
  mixed : Mixed R P H
  bend : ∀ x ∈ box I R, ∀ i, Bent R (sectionAt P i x)
  slope : Lip R P (fun _ => R/32)

theorem Tame.scale (t : Tame A b R P H) {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tame A b R (fun x => u*P x) H := by
  have c : |u| ≤ 1 := (abs_of_pos hu.1).trans_le hu.2.le
  refine ⟨continuous_const.mul t.cont,t.pos,t.row,?_,?_,?_⟩
  · intro x hx i j n z hz w hw
    rw [← mul_sub,← mul_sub,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) c).trans (t.mixed x hx i j n z hz w hw)
  · intro x hx i y hy z hz
    have a := mul_le_mul_of_nonneg_left (t.bend x hx i y hy z hz) hu.1.le
    unfold sectionAt at a ⊢
    linarith only [a,mul_le_of_le_one_left (sq_nonneg (dist y z)) hu.2.le]
  · intro x hx i z hz
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) c).trans (t.slope x hx i z hz)

end YMCS.Gibbs
end
