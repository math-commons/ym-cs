import SingleActive

/-!
# Two moments on a short time interval control the last retained heat weight
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

def countAt (f : ℝ → ℝ) (t : ℝ) := exp (2*f t - f (2*t))

lemma count_id (a : HeatList f X) (h : 0 < t) :
    mass (thermal X t)^2 = countAt f t * moments (thermal X t) 2 := by
  rw [moments_eq a h (by decide),thermal_mass a h,countAt,exp_sub]
  norm_num only [Nat.cast_ofNat]
  rw [two_mul (f t),exp_add,div_pow,sq (exp _)]
  have i := exp_pos (f (2*t))
  have j := rpow_pos_of_pos a.top t
  field_simp

lemma moments_le (e : UnitList w) : moments w 2 ≤ mass w :=
  hasSum_le (fun i => pow_le_of_le_one (e.nn i) (at_most e i) (by decide : 2 ≠ 0))
    (powers_sum e (show 0 < 2 by decide)).hasSum e.sum.hasSum

lemma at_most_count (a : HeatList f X) (h : 0 < t) : mass (thermal X t) ≤ countAt f t := by
  have b := thermal_list a h
  apply le_of_mul_le_mul_right _ (one_pos.trans_le (mass_one b))
  rw [← sq,count_id a h]
  exact mul_le_mul_of_nonneg_left (moments_le b) (exp_pos _).le

lemma moment_cap (e : UnitList w) (r : ℕ) :
    moments w 2 + ((r:ℝ)+1)*w r ≤ (1+w r) * mass w := by
  have q := (powers_sum e (show 0 < 2 by decide)).hasSum
  have s := e.sum.hasSum.mul_left (1+w r)
  have b := (s.sub q).summable
  have p (i : ℕ) : 0 ≤ (1+w r)*w i - w i^2 := by
    nlinarith [e.nn i,e.nn r,at_most e i]
  have j : (r+1:ℝ)*w r ≤ (1+w r)*mass w - moments w 2 := by
    refine le_trans ?_ ((b.sum_le_tsum (range (r+1)) (fun i _ => p i)).trans_eq (s.sub q).tsum_eq)
    rw [show ((r:ℝ)+1)*w r = ∑ _ ∈ range (r+1), w r by simp]
    refine sum_le_sum fun i y => ?_
    have v := e.order (show i ≤ r by have := mem_range.mp y;omega)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (at_most e i)) (sub_nonneg.mpr v)]
  linarith

#print axioms count_id
#print axioms moments_le
#print axioms at_most_count
#print axioms moment_cap

end YMCS.Five.Exterior.OneSquare.Thin
