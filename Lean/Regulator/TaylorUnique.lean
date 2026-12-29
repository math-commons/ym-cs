import TotalOrders

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

namespace Jet
variable {I : Type} [Fintype I] {f g : ℝ → ℂ} {d : ℕ} (c : ℕ → ℂ)

def poly (d : ℕ) (c : ℕ → ℂ) (s : ℝ) := ∑ i ∈ range (d+1), (s:ℂ)^i * c i
def small (d : ℕ) (f : ℝ → ℂ) :=
  Tendsto (fun t : ℝ => f t / (t:ℂ)^d) (𝓝[≠] 0) (𝓝 0)

lemma factor (s : ℝ) :
    poly (d+1) c s = c 0 + (s:ℂ) * poly d (fun i => c (i+1)) s := by
  rw [poly,sum_range_succ',poly,mul_sum,add_comm]
  simp only [pow_zero,one_mul,pow_succ',mul_assoc]

lemma constant (b : small d (poly d c)) : c 0 = 0 := by
  have a : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have u := (show Continuous (poly d c) by unfold poly; fun_prop).continuousAt
    (x := 0) |>.tendsto.comp a
  have p := (Complex.continuous_ofReal.tendsto _).comp a
  have v := b.mul (p.pow d)
  rw [zero_mul] at v
  have z : poly d c 0 = 0 := by
    refine tendsto_nhds_unique u (v.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht))
  simpa [poly,sum_range_succ'] using z

theorem zero (b : small d (poly d c)) (s : ℝ) : poly d c s = 0 := by
  induction d generalizing c with
  | zero => simpa [poly] using constant c b
  | succ n ih =>
    have e := constant c b
    rw [factor,e,zero_add,ih]
    · rw [mul_zero]
    refine b.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have z : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [factor,e,zero_add]
    field_simp
    ring

end Jet
end
end YMCS.Degrees
