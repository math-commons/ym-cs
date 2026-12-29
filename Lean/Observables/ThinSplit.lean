import ThinMass

/-!
# A square-root improvement in the heat-weight separation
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

lemma square_cap (e : UnitList w) (r : ℕ) :
    4*((r:ℝ)+1)*w r * moments w 2 ≤ (1+w r)^2 * mass w^2 := by
  have j := moment_cap e r
  have v : 0 ≤ moments w 2 := tsum_nonneg fun _ => sq_nonneg _
  have y := e.nn r
  have p := pow_le_pow_left₀ (show 0 ≤ moments w 2 + ((r:ℝ)+1)*w r by positivity) j 2
  rw [mul_pow] at p
  exact le_trans (by nlinarith only [sq_nonneg (moments w 2 - ((r:ℝ)+1)*w r)]) p

theorem separation (a : HeatList f X) (h : 0 < t) (r : ℕ) :
    4*((r:ℝ)+1)*thermal X t r ≤ (1+thermal X t r)^2 * countAt f t := by
  have b := thermal_list a h
  have y := square_cap b r
  rw [count_id a h,← mul_assoc] at y
  have v : 0 < moments (thermal X t) 2 := by
    rw [moments_eq a h (by decide)]
    exact div_pos (exp_pos _) (pow_pos (rpow_pos_of_pos a.top t) _)
  exact le_of_mul_le_mul_right y v

theorem split (a : HeatList f X) (h : 0 < t)
    (b : countAt f t ≤ ((r:ℝ)+1)*(1-u^2)) :
    u*(1+thermal X t r) ≤ 1-thermal X t r := by
  have v := (separation a h r).trans
    (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  have j : 4*thermal X t r ≤ (1+thermal X t r)^2 * (1-u^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
    linarith only [v]
  have y := (thermal_list a h).nn r
  by_contra! i
  have z := sub_nonneg.mpr (at_most (thermal_list a h) r)
  nlinarith only [j,mul_pos (sub_pos.mpr i)
    (show 0 < u*(1+thermal X t r)+(1-thermal X t r) by linarith only [z,i])]

lemma suppressed (a : HeatList f X) (h : 0 < t) (p : 0 ≤ u)
    (b : countAt f t ≤ ((r:ℝ)+1)*(1-u^2)) : thermal X t r ≤ exp (-u) := by
  have v := split a h b
  linarith only [v,add_one_le_exp (-u),mul_nonneg p ((thermal_list a h).nn r)]

#print axioms square_cap
#print axioms separation
#print axioms split
#print axioms suppressed

end YMCS.Five.Exterior.OneSquare.Thin
