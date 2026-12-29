import RankExpanding
/-! Separate monotonicity of the pressure and of the heat trace in ground units, at arbitrary positive real lengths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

namespace LimitRank
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

lemma thermal_anti (h : HeatList f X) (ht : 0 < t) (u : t ≤ s) (i : ℕ) :
    thermal X s i ≤ thermal X t i := by
  have q := h.top
  have b := h.1 i
  unfold thermal
  rw [← Real.div_rpow b q.le,← Real.div_rpow b q.le]
  exact rpow_le_rpow_of_exponent_ge' (div_nonneg b q.le)
    ((div_le_one q).mpr (h.2.1 (Nat.zero_le i))) ht.le u

lemma mass_anti (h : HeatList f X) (ht : 0 < t) (u : t ≤ s) :
    mass (thermal X s) ≤ mass (thermal X t) :=
  (thermal_list h (ht.trans_le u)).sum.tsum_le_tsum (thermal_anti h ht u) (thermal_list h ht).sum

lemma log_mass (h : HeatList f X) (ht : 0 < t) :
    log (mass (thermal X t)) = f t - t * log (X 0) := by
  rw [mass,(thermal_sum h ht).tsum_eq,log_div (exp_pos _).ne' (rpow_pos_of_pos h.top t).ne',
    log_exp,log_rpow h.top]

lemma log_mass_nn (h : HeatList f X) (ht : 0 < t) : t * log (X 0) ≤ f t :=
  sub_nonneg.mp ((log_mass h ht) ▸ log_nonneg (mass_one (thermal_list h ht)))

lemma log_mass_anti (h : HeatList f X) (ht : 0 < t) (u : t ≤ s) :
    f s - s * log (X 0) ≤ f t - t * log (X 0) := by
  rw [← log_mass h ht,← log_mass h (ht.trans_le u)]
  exact Real.log_le_log (one_pos.trans_le (mass_one (thermal_list h (ht.trans_le u))))
    (mass_anti h ht u)

lemma press_line (h : HeatList f X) (ht : 0 < t) (u : t ≤ s) :
    f s * t ≤ f t * s := by
  have b := log_mass_nn h ht
  linarith only [mul_le_mul_of_nonneg_left (log_mass_anti h ht u) ht.le,
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr u)]

def dens (F : Box) (t x y : ℝ) := F t x y / (t*x*y)

lemma dens_axis (h : Trace F) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) (u : t ≤ s) :
    dens F s x y ≤ dens F t x y := by
  have hs := ht.trans_le u
  unfold dens
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (press_line (h.lists hx hy).choose_spec ht u) hx.le) hy.le

lemma dens_turn (h : Trace F) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    dens F t x y = dens F y t x := by
  rw [dens,dens,h.turn ht hx hy,show t*x*y = y*t*x by ring]

theorem dens_anti (h : Trace F) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (a : t ≤ s) (b : x ≤ R) (c : y ≤ K) : dens F s R K ≤ dens F t x y := by
  have hs := ht.trans_le a
  have hR := hx.trans_le b
  have hK := hy.trans_le c
  refine (dens_axis h ht hR hK a).trans ?_
  rw [dens_turn h ht hR hK,dens_turn h ht hx hy]
  refine (dens_axis h hy ht hR c).trans ?_
  rw [dens_turn h hy ht hR,dens_turn h hy ht hx]
  exact dens_axis h hx hy ht b

end LimitRank

end Exterior
end YMCS.Five
end
