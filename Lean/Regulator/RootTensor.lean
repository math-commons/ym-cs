import RootShell
/-! Ordered tensors, with the last slot fixed. The norm uses a
supremum over root slots, so the estimate does not require
translation invariance of representatives or intermediate tensors. -/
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
open VacuumDensity Mixed
variable {p : ℕ} {K : ℝ}

abbrev Tensor (N : Shape) (p : ℕ) := AngleSlot N → ListOf N p → ℝ

def weightAt (t : ℝ) (u : AngleSlot N) (v : ListOf N p) :=
  ∏ j, weight t (apart u (v j))

def rooted (t : ℝ) (T : Tensor N p) (u : AngleSlot N) :=
  ∑ v, weightAt t u v * |T u v|

def Bounded (t K : ℝ) (T : Tensor N p) : Prop := ∀ u, rooted t T u ≤ K

lemma w_pos (t : ℝ) (u : AngleSlot N) (v : ListOf N p) :
    0 ≤ weightAt t u v :=
  prod_nonneg fun _ _ => weight_nn _ _

lemma Bounded.add {U : ℝ} {T W : Tensor N p} (g : Bounded t K T) (h : Bounded t U W) :
    Bounded t (K+U) (fun u v => T u v + W u v) := by
  intro u
  refine le_trans ?_ (add_le_add (g u) (h u))
  rw [rooted,rooted,rooted,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (w_pos _ _ _)

def sheet (S : EdgeRows l M) (e : AngleSlot (fine l M))
    (v : ListOf (fine l M) p) (y : ListOf M p) := ∏ j, based S e (v j) (y j)

def applyAt (S : EdgeRows l M) (T : Tensor (fine l M) p)
    (f : AngleSlot M) (y : ListOf M p) :=
  (l.val:ℝ) * ∑ e, lin S e f * ∑ v, T e v * sheet S e v y

lemma sheet_total (S : EdgeRows l M) (v : ListOf (fine l M) p) :
    ∑ y : ListOf M p, weightAt t f y * |sheet S e v y| =
      ∏ j, rootedRow t f (based S e (v j)) := by
  simp only [sheet,weightAt,Finset.abs_prod,← prod_mul_distrib]
  exact Fintype.prod_sum (κ := fun _ : Fin p => AngleSlot M)
    (fun j k => weight t (apart f k) * |based S e (v j) k|) |>.symm

lemma sheet_bound (s : Representative B P S r (Z/l.val)) (g : Extension B r D)
    (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D) (ht : 0 ≤ t) (d : t ≤ r/24)
    (v : ListOf (fine l M) p) :
    ∑ y : ListOf M p, weightAt t f y * |sheet S e v y| ≤
      (slotPrice r Z D / l.val^2)^p * exp (r/8*travel l f e)^p * weightAt t e v := by
  rw [sheet_total,← mul_pow]
  refine (prod_le_prod (fun i _ => sum_nonneg (fun j _ =>
    mul_nonneg (weight_nn _ _) (abs_nonneg _))) (fun j _ => slot_sum f e (v j) s g hr hz hd ht d)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

lemma regroup {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : J → ℝ) (q : J → I → ℝ) :
    ∑ i, w i * |∑ j, c j * q j i| ≤ ∑ j, |c j| * ∑ i, w i * |q j i| := by
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hw i)).trans_eq ?_
  simp only [mul_sum,abs_mul]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma slice_bound (s : Representative B P S r (Z/l.val)) (g : Extension B r D)
    (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D) (ht : 0 ≤ t) (d : t ≤ r/24)
    {T : Tensor (fine l M) p} (h : Bounded t K T) :
    ∑ y, weightAt t f y * |∑ v, T e v * sheet S e v y| ≤
      (slotPrice r Z D / l.val^2)^p * exp (r/8*travel l f e)^p * K := by
  have k := slot_nn r hz hd
  refine (regroup _ (w_pos _ _) (T e) (sheet S e)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h e) (by positivity))
  rw [rooted,mul_sum]
  apply sum_le_sum
  intro v _
  rw [← mul_assoc, mul_comm _ |T e v|]
  exact mul_le_mul_of_nonneg_left (sheet_bound f e s g hr hz hd ht d v) (abs_nonneg _)

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
