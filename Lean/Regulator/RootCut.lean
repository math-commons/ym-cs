import RootLeg
/-! A single-valued cutoff gauge around the last fine base. The
potential is set to zero outside one coarse unit. Its discrete jump is
allowed. The near estimate uses the smaller radius l/3 minus one. -/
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

def cap (o : Site (fine l M)) (A : Links (fine l M) (Row M)) (x : Site (fine l M)) :=
  if gap x o ≤ l.val then Ward.Path.gauge o x A else 0

def adjusted (o : Site (fine l M)) (A : Links (fine l M) (Row M)) :=
  Axial.turn A (cap o A)

lemma positive_block (l : ℕ+) : (1:ℝ) ≤ l.val := by exact_mod_cast l.property

lemma next_near (i : Axis) :
    gap (x + d _ i) o ≤ gap x o + 1 :=
  (dist_triangle _ (locate x) _).trans
    ((add_le_add ((actualGrid _).hop _ _) le_rfl).trans_eq (add_comm ..))

lemma near_eq (i : Axis) (h : 3*(gap x o + 1) ≤ l.val) :
    adjusted o A x i = A x i - Ward.Path.gradient o x A i := by
  have g := gap_nn x o
  rw [adjusted,Axial.turn,cap,cap,if_pos (by linarith : gap x o ≤ l.val),
    if_pos ((next_near o x i).trans (by linarith)),Ward.Path.gradient]
  abel

lemma safe (i : Axis) (h : 3*(gap x o + 1) ≤ l.val) : close o x i := by
  by_contra f
  have t : (((fine l M) i).val : ℝ) ≤ 2*(gap x o + 1) :=
    Ward.Path.seam (actualGrid _) o x f
  have a : l.val ≤ ((fine l M) i).val := Nat.le_mul_of_pos_right l.val (M i).property
  linarith [show (l.val:ℝ) ≤ ((fine l M) i).val by exact_mod_cast a,gap_nn x o]

lemma local_move (hr : 0 ≤ r) (h : gap x o ≤ l.val) {y : Site (fine l M)} (k : around o x y)
    {v : Row M} (g : mass l r y v ≤ a) :
    mass l r x v ≤ exp (r*8)*a := by
  have d : dist (scaledSite l x) (scaledSite l y) ≤ 8 := by
    rw [scaledSite,scaledSite,Ward.Path.scaled (by positivity),dist_comm,one_div,
      inv_mul_le_iff₀ (by positivity)]
    change gap y x ≤ _
    exact k.trans (by linarith [positive_block l])
  exact (MatrixData.shift hr x y v d).trans (mul_le_mul_of_nonneg_left g (exp_pos _).le)

def cutPrice (r a : ℝ) := 6*exp (r*8)*a

lemma cap_mass (hr : 0 ≤ r) (ha : 0 ≤ a)
    (s : ∀ y i, mass l r y (A y i) ≤ a/l.val) :
    mass l r x (cap o A x) ≤ cutPrice r a := by
  unfold cap cutPrice
  split
  · rename_i h
    have t := gauge_mass o x A (show 0 ≤ exp (r*8)*(a/l.val) by positivity)
      (fun y k i => local_move o x hr h k (s y i))
    refine t.trans ?_
    calc
      _ ≤ 3*(2*l.val)*(exp (r*8)*(a/l.val)) :=
        mul_le_mul_of_nonneg_right (by linarith [positive_block l]) (by positivity)
      _ = _ := by field_simp; ring
  simp only [mass,Pi.zero_apply,abs_zero,mul_zero,sum_const_zero]
  positivity

def jumpPrice (r a : ℝ) := cutPrice r a + a + exp (r*1)*cutPrice r a

lemma boundary (hr : 0 ≤ r) (ha : 0 ≤ a)
    (s : ∀ y i, mass l r y (A y i) ≤ a/l.val) (i : Axis) :
    mass l r x (adjusted o A x i) ≤ jumpPrice r a := by
  have k : dist (scaledSite l x) (scaledSite l (x+d _ i)) ≤ 1 :=
    (unit_step x i).trans (div_le_self zero_le_one (positive_block _))
  refine (mass_minus _ _ _ _ _).trans (add_le_add ((Axial.plus _ _ _).trans
    (add_le_add (cap_mass o x A hr ha s) ((s x i).trans (div_le_self ha (positive_block _))))) ?_)
  exact (MatrixData.shift hr _ _ _ k).trans
    (mul_le_mul_of_nonneg_left (cap_mass o _ A hr ha s) (exp_pos _).le)

lemma inside (hr : 0 ≤ r) (hb : 0 ≤ b)
    (v : Axial.Bends A r (b/l.val^2)) (i : Axis) (h : 3*(gap x o + 1) ≤ l.val) :
    mass l r x (adjusted o A x i) ≤ 2*(gap x o+1)*(exp (r*8)*(b/l.val^2)) := by
  rw [near_eq o x A i h]
  have j : gap x o ≤ l.val := by linarith [gap_nn x o]
  exact residual_mass o x A (by positivity)
    (fun y k p q => local_move o x hr j k (v y p q)) i (safe o x i h)

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
