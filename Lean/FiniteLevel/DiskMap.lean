import DiskGoal
/-!
# A spatial width as a fractional linear function on the disk
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Metric

def slope (R : ℝ) := 1 - 1/R
def point (R : ℝ) (z : ℂ) := (1:ℂ)/2 / (1-slope R*z)
def width (R x : ℝ) := (1:ℝ)/2 / (1-slope R*x)
def node (R y : ℝ) := (1-1/(2*y)) / slope R

lemma slope_bounds (a : 1 < R) : 0 < slope R ∧ slope R < 1 := by
  have p := zero_lt_one.trans a
  unfold slope
  exact ⟨sub_pos.mpr ((div_lt_one p).mpr a),sub_lt_self _ (one_div_pos.mpr p)⟩

lemma disk_norm (a : 1 < R) {z : ℂ} (b : z ∈ closedBall (0:ℂ) 1) :
    ‖(slope R:ℂ)*z‖ < 1 := by
  rw [mem_closedBall,dist_zero_right] at b
  obtain ⟨l,h⟩ := slope_bounds a
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos l]
  exact (mul_le_of_le_one_right l.le b).trans_lt h

lemma disk_unit (a : 1 < R) {z : ℂ} (b : z ∈ closedBall (0:ℂ) 1) :
    1-(slope R:ℂ)*z ≠ 0 := by
  have h := disk_norm a b
  intro d
  rw [← sub_eq_zero.mp d,norm_one] at h
  exact h.false

theorem disk_right (a : 1 < R) {z : ℂ} (b : z ∈ closedBall (0:ℂ) 1) :
    1/4 ≤ (point R z).re := by
  let v : ℂ := (slope R:ℂ)*z
  have g : 0 < Complex.normSq (1-v) := Complex.normSq_pos.mpr (disk_unit a b)
  have k : Complex.normSq v ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (disk_norm a b).le
  have e : Complex.normSq (1-v) ≤ 2*(1-v).re := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im] at k ⊢
    nlinarith
  change 1/4 ≤ ((1:ℂ)/2 / (1-v)).re
  rw [Complex.div_re]
  norm_num
  field_simp
  rw [Complex.sub_re,Complex.one_re] at e
  linarith

lemma point_eq (R x : ℝ) : point R x = (width R x:ℂ) := by
  simp [point,width]

lemma width_zero (R : ℝ) : width R 0 = 1/2 := by simp [width]

lemma width_half (a : 1 < R) (i : 0 ≤ x) (j : x < 1) : 1/2 ≤ width R x := by
  obtain ⟨l,h⟩ := slope_bounds a
  have q : 0 < 1 - slope R*x :=
    sub_pos.mpr ((mul_le_of_le_one_right l.le j.le).trans_lt h)
  exact (le_div_iff₀ q).mpr (by nlinarith)


lemma node_width (a : 1 < R) (i : 1 ≤ y) : width R (node R y) = y := by
  have p := zero_lt_one.trans_le i
  have h := (slope_bounds a).1
  unfold width node
  rw [mul_div_cancel₀ _ h.ne',sub_sub_cancel]
  field_simp

lemma node_bounds (a : 1 < R) (i : 1 ≤ y) (j : 4*y ≤ R) :
    0 ≤ node R y ∧ node R y ≤ 1-1/R := by
  have p := zero_lt_one.trans_le i
  have h := (slope_bounds a).1
  have v := zero_lt_one.trans a
  have w : 2/R ≤ 1/(2*y) := by
    field_simp
    linarith
  unfold node
  refine ⟨div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))) h.le,?_⟩
  rw [div_le_iff₀ h]
  unfold slope
  rw [show 2/R = 2*(1/R) by ring] at w
  linarith only [w,sq_nonneg (1/R)]

#print axioms node_width
#print axioms node_bounds
#print axioms slope_bounds
#print axioms disk_norm
#print axioms disk_unit
#print axioms disk_right
#print axioms point_eq
#print axioms width_zero
#print axioms width_half

end YMCS.Marked.FiniteLevel.ThinDisk
