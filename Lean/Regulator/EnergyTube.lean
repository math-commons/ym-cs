import OneLinkPrices
import RealLoss
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
def count (M : Shape) := (Fintype.card (Site M):ℝ)

lemma count_ge (M : Shape) : 1 ≤ count M := by
  unfold count
  exact_mod_cast (show 1 ≤ Fintype.card (Site M) from Fintype.card_pos)

lemma count_pos (M : Shape) : 0 < count M := zero_lt_one.trans_le (count_ge M)

lemma count_node (M : Shape) : (Fintype.card (Node M):ℝ) + 1 = count M := by
  unfold count
  exact_mod_cast Node.count M

lemma count_link (M : Shape) : (Fintype.card (Site M × Axis):ℝ) = 3*count M := by
  rw [Fintype.card_prod,show Fintype.card Axis = 3 by simp [Axis]]
  unfold count
  push_cast
  ring

theorem all_low {t : ℝ} (U : Field M) (h : 0 < allLinks (ball t) U) :
    energy U ≤ 48 * count M * t ∧
    ∀ x i j, defect (face U x i j) ≤ 16*t := by
  have d := in_ball U h
  constructor
  · refine (loop_count U).trans (le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) (fun e _ => d e)) (by norm_num : (0:ℝ) ≤ 16)) ?_)
    rw [sum_const,nsmul_eq_mul,card_univ,count_link]
    exact le_of_eq (by ring)
  · intro x i j
    refine (face_price U x i j).trans ?_
    linarith only [d (x,i),d (Torus.step x i,j),d (Torus.step x j,i),d (x,j)]

def flat (r : ℝ) (U : Field M) := ∀ x i j, defect (face U x i j) ≤ r

/-- Two pointwise inputs to the estimate of the needed moment.
The only lower comparison is on a face cap. The upper comparison
is required on the whole retained support. -/
structure Envelope (F : Field M → ℝ) (B r C c d : ℝ) : Prop where
  inner : ∀ U, flat r U →
    F 1 * exp (-(C * count M) - d*B*energy U) ≤ F U
  outer : ∀ U, F U ≠ 0 →
    F U ≤ F 1 * exp (C * count M) * gauge (c*B) U

variable {F : Field M → ℝ} {B r C c d u : ℝ}

theorem Envelope.tube (e : Envelope F B r C c d) (s : 0 ≤ d)
    (h : 1 ≤ u) (b : B = u^2) (a : 16 ≤ r*B) (p : 0 ≤ F 1)
    (U : Field M) (k : 0 < allLinks (ball ((u⁻¹)^2)) U) :
    F 1 * exp (-(C+48*d)*count M) ≤ F U := by
  have y := zero_lt_one.trans_le h
  have x := all_low U k
  rw [b] at a
  have j : flat r U := by
    intro v i j
    refine (x.2 v i j).trans ?_
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact a
  refine le_trans ?_ (e.inner U j)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) p
  have t : d * B * energy U ≤ 48 * d * count M := by
    rw [b]
    refine (mul_le_mul_of_nonneg_left x.1 (by positivity : 0 ≤ d*u^2)).trans_eq ?_
    field_simp
  linarith only [t]

end
end YMCS.Torus.Vacuum.Forest
