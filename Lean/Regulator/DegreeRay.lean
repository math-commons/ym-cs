import DegreeCut

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost MeanSeries Evaluation
variable {J : Type*}

variable (u : J → ℝ) (h : ∀ j, |u j| ≤ 1)

def ray (F : Series J) (x : ℝ) :=
  ∑' m, (x:ℂ)^deg m * (Occurrence.power (fun i => u i) m * entry m F)

lemma value_scaled (x : ℝ) (m : J →₀ ℕ) :
    Occurrence.power (fun i => ↑((x • u) i)) m =
      (x:ℂ)^deg m * Occurrence.power (fun i => u i) m := by
  simp only [Occurrence.power,Finsupp.prod,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,deg,slots,card_sigma,card_range]

lemma on_ray (F : Series J) (x : ℝ) (hx : ∀ j, |(x • u) j| ≤ 1) :
    ray u F x = evaluate (unitPoint (x • u) hx) F := by
  change _ = ∑' m, Occurrence.power (fun i => ↑((x • u) i)) m * entry m F
  simp only [ray,value_scaled,mul_assoc]

include h

lemma inside {x : ℝ} (hx : |x| ≤ 1) (i : J) : |(x • u) i| ≤ 1 := by
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_one₀ hx (abs_nonneg _) (h _)

lemma unit (F : Series J) : ray u F 1 = evaluate (unitPoint u h) F := by
  simpa using on_ray u F 1 (inside u h (by simp))

lemma split_ray (F : Series J) (d : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ray u (fromDegree d F) x =
    ray u (degreePart d F) x + ray u (fromDegree (d+1) F) x := by
  simp only [on_ray u _ x (inside u h hx),split_off F d,map_add]

omit h in
lemma part_ray (F : Series J) (d : ℕ) (x : ℝ) :
    ray u (degreePart d F) x = (x:ℂ)^d * ray u (degreePart d F) 1 := by
  rw [ray,ray,← tsum_mul_left]
  refine tsum_congr fun m => ?_
  by_cases t : deg m = d
  · simp [t]
  · simp [degreePart,select_entry,t]

lemma ray_bound (F : Series J) (d : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ‖ray u (fromDegree d F) x‖ ≤ |x|^d * ‖F‖ := by
  have b := (absolute F).1.hasSum.mul_left (|x|^d)
  refine (tsum_of_norm_bounded b ?_).trans (mul_le_mul_of_nonneg_left (absolute F).2 (by positivity))
  intro m
  change ‖(x:ℂ)^deg m * ((unitPoint u h).atM m * entry m (fromDegree d F))‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,fromDegree,select_entry]
  split
  next hd =>
    exact mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) hx hd)
      (bounded (unitPoint u h) m F) (norm_nonneg _) (by positivity)
  next => simp; positivity

end
end YMCS.Degrees
