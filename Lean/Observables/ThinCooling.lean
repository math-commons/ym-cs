import ThinSplit

/-!
# Cooling from an arbitrary real short time to unit time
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

lemma one_step (a : HeatList f X) (h : 0 < t) (b : t ≤ 1/2) (i : ℕ) :
    thermal X 1 i = thermal X t i * thermal X t i ^ ((1-t)/t) := by
  have v := (thermal_list a h).nn i
  rw [← Real.rpow_one (thermal X t i)] -- both occurrences on the right
  rw [← Real.rpow_mul v,one_mul,
    ← Real.rpow_add_of_nonneg v one_pos.le (div_nonneg (by linarith) h.le),
    thermal_power a,show (1+(1-t)/t)*t = 1 by field_simp;ring]

lemma cool (a : HeatList f X) (h : 0 < t) (b : t ≤ 1/2)
    (u : 0 ≤ B) (v : thermal X t r ≤ exp (-(B*t))) (i : ℕ) :
    thermal X 1 (i+r) ≤ thermal X t (i+r) * exp (-B/2) := by
  have j := thermal_list a h
  have c := (j.order (Nat.le_add_left r i)).trans v
  rw [one_step a h b]
  apply mul_le_mul_of_nonneg_left _ (j.nn _)
  refine (Real.rpow_le_rpow (j.nn _) c (div_nonneg (by linarith) h.le)).trans ?_
  rw [← Real.exp_mul,exp_le_exp]
  rw [show -(B*t)*((1-t)/t) = -B*(1-t) by field_simp]
  nlinarith

theorem tail_bound (a : HeatList f X) (h : 0 < t) (b : t ≤ 1/2)
    (u : 0 ≤ B) (v : countAt f t ≤ ((r:ℝ)+1)*(1-(B*t)^2)) :
    tail X r 1 ≤ ((r:ℝ)+1)*exp (-B/2) := by
  have j := thermal_list a h
  have d := suppressed a h (mul_nonneg u h.le) v
  have s := (summable_nat_add_iff r).mpr (thermal_list a one_pos).sum
  have p : mass (thermal X t) ≤ (r:ℝ)+1 :=
    (at_most_count a h).trans (v.trans (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (sq_nonneg _))))
  exact (hasSum_le (cool a h b u d) s.hasSum
    (((summable_nat_add_iff r).mpr j.sum).hasSum.mul_right _)).trans
    (mul_le_mul_of_nonneg_right ((Summable.tsum_le_tsum_of_inj
      (fun i => i+r) (fun _ _ e => Nat.add_right_cancel e) (fun i _ => j.nn i)
      (fun _ => le_rfl) ((summable_nat_add_iff r).mpr j.sum) j.sum).trans p) (exp_pos _).le)

theorem cover (a : HeatList f X) (h : 0 < t) (b : t ≤ 1/2)
    (u : 0 ≤ B) (v : countAt f t ≤ ((r:ℝ)+1)*(1-(B*t)^2)) :
    fraction X r 1 ≤ ((r:ℝ)+1)*exp (-B/2) :=
  (div_le_self (tail_nonneg a r one_pos) (mass_one (thermal_list a one_pos))).trans
    (tail_bound a h b u v)

#print axioms one_step
#print axioms cool
#print axioms tail_bound
#print axioms cover

end YMCS.Five.Exterior.OneSquare.Thin
