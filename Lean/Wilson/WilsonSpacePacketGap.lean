import WilsonSpacePacketTotal
/-!
# Price of two half-circle slots rounded separately
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked

open scoped ENNReal
variable {s t θ : ℝ} {p q S : ℕ} {v : ℤ → ℝ}


def gap (S : ℕ) (s t : ℝ) : ℤ := ⌊s/2*S⌋ + ⌊t/2*S⌋

lemma gap_range (b : 0 < S)
    (a : s ∈ Set.Ioo (0:ℝ) 1) (d : t ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ gap S s t ∧ gap S s t < S := by
  have i := a.1
  have j := d.1
  refine ⟨add_nonneg (Int.floor_nonneg.mpr (by positivity))
    (Int.floor_nonneg.mpr (by positivity)),?_⟩
  have l : s/2 + t/2 < 1 := by linarith [a.2,d.2]
  have r : (gap S s t : ℝ) < S := by
    rw [gap,Int.cast_add]
    refine (add_le_add (Int.floor_le _) (Int.floor_le _)).trans_lt ?_
    rw [← add_mul]
    exact mul_lt_of_lt_one_left (by positivity) l
  exact_mod_cast r

lemma half_price (θ : ℝ) (i : 0 < s) :
    20*Real.exp θ * (s/2)^(-θ) = 2^θ * (20*Real.exp θ * s^(-θ)) := by
  rw [Real.div_rpow i.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
  ring

theorem gap_price (r : Cool S θ v)
    (a : s ∈ Set.Ioo (0:ℝ) 1) (d : t ∈ Set.Ioo (0:ℝ) 1) :
    v (gap S s t) ≤ 2^θ * envelope θ s := by
  obtain ⟨z,e⟩ := gap_range r.period a d
  have i := a.1
  have j := sub_pos.mpr a.2
  rw [envelope,mul_add,mul_add]
  by_cases c : 2 * gap S s t ≤ S
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← half_price _ i]
    refine r.edge (by positivity) _ z c ?_
    have p := d.1
    have w : 0 ≤ ⌊t/2*S⌋ := Int.floor_nonneg.mpr (by positivity)
    rw [gap,Int.cast_add]
    linarith only [Int.lt_floor_add_one (s/2*S),Int.cast_nonneg (R:=ℝ) w]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [← half_price _ j,← r.turn]
  refine r.edge (by positivity) _ (by omega) (by omega) ?_
  rw [Int.cast_sub,Int.cast_natCast,gap,Int.cast_add]
  linarith only [Int.floor_le (s/2*S),Int.floor_le (t/2*S),
    mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) S) d.2.le]

#print axioms gap_range
#print axioms gap_price
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
