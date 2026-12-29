import RectangleEntropy

/-!
# Cooling an energy bound with the full two-temperature entropy
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Rectangle
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D H K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

lemma cell (w : HeatList f X) (u : 0 < a) (h : a < 1)
    (g : thermal X 1 r ≤ exp (-M)) (i : ℕ) :
    thermal X 1 (i+r) ≤ thermal X a (i+r) * exp (-M*(1-a)) := by
  have o := thermal_list w one_pos
  have j := o.nn (i+r)
  have b := (o.order (Nat.le_add_left r i)).trans g
  have d := rpow_le_rpow j b (sub_nonneg.mpr h.le)
  have k := mul_le_mul_of_nonneg_left d (rpow_nonneg j a)
  rw [← Real.rpow_add_of_nonneg j u.le (sub_nonneg.mpr h.le),show a+(1-a)=1 by ring,
    rpow_one,thermal_power w,mul_one,← exp_mul] at k
  exact k

lemma population (w : HeatList f X) (u : 0 < a) (h : a < 1)
    (g : thermal X 1 r ≤ exp (-M)) :
    tail X r 1 ≤ mass (thermal X a) * exp (-M*(1-a)) := by
  have j := thermal_list w u
  have s := (summable_nat_add_iff r).mpr (thermal_list w one_pos).sum
  exact (hasSum_le (cell w u h g) s.hasSum
    (((summable_nat_add_iff r).mpr j.sum).hasSum.mul_right _)).trans
    (mul_le_mul_of_nonneg_right (Summable.tsum_le_tsum_of_inj
      (fun i => i+r) (fun _ _ e => Nat.add_right_cancel e) (fun i _ => j.nn i)
      (fun _ => le_rfl) ((summable_nat_add_iff r).mpr j.sum) j.sum) (exp_pos _).le)

theorem cooling (w : HeatList f X) (u : 0 < a) (h : a < b) (v : b ≤ 1)
    (g : thermal X 1 r ≤ exp (-M)) :
    fraction X r 1 ≤ exp ((1-a)*(renyi f a b-M)) := by
  have o := one_pos.trans_le (mass_one (thermal_list w one_pos))
  have l := one_pos.trans_le (mass_one (thermal_list w u))
  have j := h.trans_le v
  rw [fraction,div_le_iff₀ o]
  apply (population w u j g).trans
  rw [← log_le_log_iff (mul_pos l (exp_pos _)) (mul_pos (exp_pos _) o),
    log_mul l.ne' (exp_pos _).ne',log_mul (exp_pos _).ne' o.ne',log_exp,log_exp,
    log_mass w u,log_mass w one_pos]
  linarith only [chord w u h v,
    mul_le_mul_of_nonneg_left (log_mass_nn w one_pos) (sub_nonneg.mpr j.le)]

#print axioms cell
#print axioms population
#print axioms cooling

end YMCS.Five.Exterior.OneSquare.Rectangle
