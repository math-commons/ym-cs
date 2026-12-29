import RootTensor
/-! The homogeneous transport is small in degrees three and four.
One link slot is untreated, the others use the cutoff gradient. -/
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

def factor (l : ℕ+) (p : ℕ) (r Z D : ℝ) :=
  (l.val:ℝ)^3 * (Z*shellPrice r) * (slotPrice r Z D/l.val^2)^p

def fixedPrice (p : ℕ) (r Z D : ℝ) := Z*shellPrice r * slotPrice r Z D ^ p

lemma fixedPrice_nn (p : ℕ) (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D) :
    0 ≤ fixedPrice p r Z D := by
  have a := slot_nn r hz hd
  unfold fixedPrice shellPrice
  positivity

lemma cubics (l : ℕ+) (r Z D : ℝ) :
    factor l 2 r Z D = fixedPrice 2 r Z D/l.val := by
  unfold factor fixedPrice
  field_simp

lemma quartics (l : ℕ+) (r Z D : ℝ) :
    factor l 3 r Z D = fixedPrice 3 r Z D/l.val^3 := by
  unfold factor fixedPrice
  field_simp

theorem transport (s : Representative B P S r (Z/l.val)) (g : Extension B r D)
    (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D) (ht : 0 ≤ t) (d : t ≤ r/24)
    (hp : p ≤ 4) (hk : 0 ≤ K) {T : Tensor (fine l M) p} (h : Bounded t K T) :
    Bounded t (factor l p r Z D * K) (applyAt S T) := by
  intro f
  let q (e : AngleSlot (fine l M)) (y : ListOf M p) := ∑ v, T e v * sheet S e v y
  let R := (slotPrice r Z D / l.val^2)^p * K
  have u := slot_nn r hz hd
  have z : 0 ≤ R := by unfold R; positivity
  have h₁ := regroup (weightAt t f) (w_pos _ _) (fun i => lin S i f) q
  have h₂ : ∑ j, |lin S j f| * ∑ y, weightAt t f y * |q j y| ≤
      R * (Z*shellPrice r*l.val^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fixed_root f s hr hz hp) z)
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    refine (mul_le_mul_of_nonneg_left (slice_bound f j s g hr hz hd ht d h) (abs_nonneg _)).trans_eq ?_
    unfold R
    ring
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity :
    (0:ℝ) ≤ l.val)).trans_eq (by unfold factor R; ring))
  rw [rooted,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [applyAt,abs_mul,abs_of_pos (by positivity : (0:ℝ) < l.val),mul_left_comm]

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
