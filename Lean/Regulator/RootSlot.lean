import RootWeight
/-! A single changed slot after rescaling. The exponential loss at the
fixed root will be paid by its unchanged link row. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory
namespace RootGauge
variable {l : ℕ+} {M N : Shape} {r a b V : ℝ}
    (o x : Site (fine l M)) (A : Links (fine l M) (Row M))

open YMCS.AnalyticHistory.Powers
variable {β τ D Z : ℝ} {F : Field (fine l M) → ℝ} {B : Branch l M β τ F}
    {P : Potential l M} {S : EdgeRows l M}

variable {t : ℝ} (f : AngleSlot M) (e i : AngleSlot (fine l M))

def apart (e i : AngleSlot N) := gap i.1.1 e.1.1

def travel (l : ℕ+) (f : AngleSlot M) (e : AngleSlot (fine l M)) :=
  dist (scaledSite l e.1.1) (rawMark l M f)

lemma travel_nn : 0 ≤ travel l f e := dist_nonneg
lemma apart_nn (a b : AngleSlot N) : 0 ≤ apart a b := dist_nonneg

lemma geometry (j : AngleSlot M) :
    apart f j ≤ travel l f e + apart e i/l.val + travel l j i := by
  have w : dist (scaledSite l e.1.1) (scaledSite l i.1.1) = apart e i/l.val := by
    rw [scaledSite,scaledSite,Ward.Path.scaled (by positivity),dist_comm,one_div,inv_mul_eq_div]
    rfl
  change dist (locate j.1.1) (locate f.1.1) ≤ _
  rw [dist_comm,← VacuumDensity.Mixed.Susceptibility.coarse_distance l f j]
  refine (dist_triangle _ (scaledSite l i.1.1) _).trans (add_le_add_left ?_ _)
  rw [← w,travel,dist_comm (scaledSite l e.1.1) (rawMark l M f)]
  exact dist_triangle _ _ _

def slotPrice (r Z D : ℝ) := buffer r^2 * kernelPrice r Z D

lemma slot_nn (r : ℝ) (hz : 0 ≤ Z) (hd : 0 ≤ D) : 0 ≤ slotPrice r Z D :=
  mul_nonneg (sq_nonneg _) (kernel_nonneg _ hz hd)

def rootedRow (t : ℝ) (f : AngleSlot M) (v : Row M) :=
  ∑ j, weight t (apart f j) * |v j|

lemma from_mass (hr : 0 < r) (ht : 0 ≤ t) (d : t ≤ r/24) (v : Row M) :
    rootedRow t f v ≤ buffer r^2 * exp (r/8 * travel l f e) *
      weight t (apart e i/l.val) * mass l r i.1.1 v := by
  rw [rootedRow,mass,mul_sum]
  apply sum_le_sum
  intro j _
  have a := three_pieces hr ht d (travel_nn f e)
    (div_nonneg (apart_nn e i) (by positivity)) (travel_nn j i) (apart_nn f j) (geometry f e i j)
  rw [mul_right_comm _ (exp (r * travel _ _ _))] at a
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right a (abs_nonneg _)

lemma time_scale (ht : 0 ≤ t) :
    exp (t*(apart e i/l.val)) ≤ exp (t*apart e i) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (div_le_self (apart_nn e i) (positive_block _)) ht)

theorem slot_sum (s : Representative B P S r (Z/l.val)) (v : Extension B r D)
    (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D) (ht : 0 ≤ t) (d : t ≤ r/24) :
    rootedRow t f (based S e i) ≤
      (slotPrice r Z D / l.val^2 * exp (r/8 * travel l f e)) * weight t (apart e i) := by
  have g : (1+apart e i/l.val)^2 * mass l r i.1.1 (based S e i) ≤
      kernelPrice r Z D / l.val^2 * (1+apart e i)^2 := based_mass s v hr.le hz hd e i
  refine (from_mass f e i hr ht d _).trans ?_
  have h := mul_le_mul g (time_scale e i ht) (exp_pos _).le
    (mul_nonneg (div_nonneg (kernel_nonneg _ hz hd) (by positivity)) (sq_nonneg _))
  have k := mul_le_mul_of_nonneg_left h
    (show 0 ≤ buffer r^2 * exp (r/8 * travel l f e) by positivity)
  unfold weight slotPrice
  convert k using 1 <;> ring

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
