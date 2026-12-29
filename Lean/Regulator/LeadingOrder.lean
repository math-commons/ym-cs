import VacuumSplit

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

namespace Jet
variable {I : Type} [Fintype I] {f g : ℝ → ℂ} {d : ℕ} (c : ℕ → ℂ)

theorem vanishes (b : small d (poly d c)) (i : ℕ) (h : i ≤ d) : c i = 0 := by
  induction d generalizing c i with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact constant c b
  | succ n ih =>
    cases i with
    | zero => exact constant c b
    | succ i =>
      refine ih (fun i => c (i+1)) ?_ i (Nat.le_of_succ_le_succ h)
      refine b.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have z : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      rw [factor,constant c b,zero_add]
      field_simp
      ring

variable (X : I → Series J) (u : J → ℝ) (h : ∀ j, |u j| ≤ 1)
    {q : ℂ} (lim : Tendsto (fun t : ℝ => SeriesGradient.total X (t • u)/(t:ℂ)^d)
      (𝓝[≠] 0) (𝓝 q))

include h lim
lemma coefficient :
    small d (poly d (fun i => SeriesGradient.total (fun j => degreePart i (X j)) u -
      if i = d then q else 0)) := by
  have w := lim.sub (project X u h d).2
  rw [sub_zero] at w
  have z := w.sub_const q
  rw [sub_self] at z
  refine z.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with t ht r
  have a : |t| ≤ 1 := by simpa [Real.norm_eq_abs] using
    (le_of_lt (show dist t 0 < 1 from r))
  have b : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have p : SeriesGradient.total (truncate X d) (t • u) =
      poly d (fun i => SeriesGradient.total (fun j => degreePart i (X j)) u) t := by
    simp only [SeriesGradient.total,truncate,single_ray u h _ d a,poly,mul_sum]
    rw [sum_comm]
  rw [p]
  simp only [poly,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_range,
    Nat.lt_succ_self,if_true]
  field_simp
  ring

theorem read_leading :
    SeriesGradient.total (fun j => degreePart d (X j)) u = q := by
  simpa [sub_eq_zero] using vanishes _ (coefficient X u h lim) d le_rfl

theorem read_head :
    SeriesGradient.total X u = q + SeriesGradient.total (fun j => fromDegree (d+1) (X j)) u := by
  have v := zero _ (coefficient X u h lim) 1
  simp only [poly,Complex.ofReal_one,one_pow,one_mul,sum_sub_distrib,sum_ite_eq',mem_range,
    Nat.lt_succ_self,if_true,sub_eq_zero] at v
  rw [← v]
  simp only [SeriesGradient.total,eval_eq _ _ h]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_sum,← map_add,← heads]

omit h lim [Fintype I] in
lemma pure (F : Series J) (n : ℕ) : degreePart n (degreePart n F) = degreePart n F := by
  apply same
  intro m
  simp only [degreePart,select_entry]
  split <;> simp

end Jet
end
end YMCS.Degrees
