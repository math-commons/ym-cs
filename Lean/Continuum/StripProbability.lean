import StripRows
/-! The probability of an initial index is the normalized full-time Boltzmann weight, independent of the additive pressure convention. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {S : Spectrum F} {d : ℕ} {A μ : ℝ}

def prob (X : ℕ → ℝ) (t : ℝ) (i : ℕ) :=
  thermal X t i / mass (thermal X t)

def probTail (X : ℕ → ℝ) (d : ℕ) (t : ℝ) := ∑' i, prob X t (i+d)

lemma prob_nn (h : HeatList f X) (p : 0 < t) (i : ℕ) :
    0 ≤ prob X t i := div_nonneg ((thermal_list h p).nn i)
  (zero_le_one.trans (mass_one (thermal_list h p)))

lemma prob_one (h : HeatList f X) (p : 0 < t) : HasSum (prob X t) 1 := by
  have w := thermal_list h p
  have a := w.sum.hasSum.div_const (mass (thermal X t))
  rw [show (∑' i, thermal X t i) = mass (thermal X t) by rfl,
    div_self (one_pos.trans_le (mass_one w)).ne'] at a
  exact a

lemma prob_tail_nn (h : HeatList f X) (p : 0 < t) (d : ℕ) : 0 ≤ probTail X d t :=
  tsum_nonneg fun _ => prob_nn h p _

lemma q_bound (S : Spectrum F) (hd : 0 < d) (p : 0 < t) (a : 0 < x) (b : 0 < y)
    (k : Cluster (weights S z t x y) d ε) :
    probTail (S.L x y) d t ≤ 48*ε := by
  have h := S.heat _ _ a b
  have w := thermal_list h p
  have q (i : ℕ) : prob (S.L x y) t i ≤ 3 * weights S z t x y i := by
    refine (div_le_self (w.nn _) (mass_one w)).trans ?_
    rw [weight_thermal S z t a b i]
    linarith only [mul_le_mul_of_nonneg_left ((k.1 0).mp hd) (w.nn i)]
  have c := (summable_nat_add_iff d).mpr (prob_one h p).summable
  have e := (summable_nat_add_iff d).mpr (three S z p a b).first.summable
  refine (c.tsum_le_tsum (fun i => q (i+d)) (e.mul_left 3)).trans ?_
  rw [tsum_mul_left]
  linarith only [k.2.2]

theorem prob_cubes (h : Fast F z d A μ) (hd : 0 < d) (l : Uniform F z (log d))
    (S : Spectrum F) (m : 0 < μ) :
    Tendsto (fun L => probTail (S.L L L) d L) atTop (𝓝 0) := by
  have u : Tendsto (fun L : ℝ => -μ*L) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr m)
  have v := ((Real.tendsto_exp_atBot.comp u).const_mul A).const_mul 48
  simp only [mul_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L p
    exact prob_tail_nn (S.heat _ _ p p) p d
  filter_upwards [eventually_gt_atTop 0,h.cluster hd l S le_rfl] with L p k
  have i : L ∈ Set.Icc L (1*L) := ⟨le_rfl,by simp⟩
  exact q_bound S hd p p p (k L i L i L i)

end Strip

end Exterior
end YMCS.Five
end
