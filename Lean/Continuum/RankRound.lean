import RankThree
/-! Pass to an actual integer and keep track of the upper bound r from the growing exterior square. -/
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

variable {S : Spectrum F} {T A B D H : ℝ} {W : ℕ → ℝ}

lemma Three.near (m : Three W A B D) (a : |A-H| ≤ ε) (b : |B-H| ≤ ε)
    (c : |D-H| ≤ ε) : ∃ d : ℕ, (∀ i, i < d ↔ 1/3 ≤ W i) ∧ |(d:ℝ)-H| ≤ 19*ε := by
  obtain ⟨d,p,q⟩ := m.count
  refine ⟨d,p,?_⟩
  rw [abs_le] at a b c q ⊢
  constructor <;> linarith only [a,b,c,q]

lemma fuel_zero (r : ℕ) : Tendsto (fuel r) atTop (𝓝 0) := by
  have b := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  have a := b.div_const (cost r ^ 8)
  rw [zero_div] at a
  unfold fuel
  exact a

lemma weight_thermal (S : Spectrum F) (z t : ℝ) (hx : 0 < x) (hy : 0 < y) (i : ℕ) :
    weights S z t x y i = thermal (S.L x y) t i * weights S z t x y 0 := by
  have p := rpow_pos_of_pos (S.heat _ _ hx hy).top t
  unfold weights thermal
  field_simp

lemma Expanding.discard (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z) :
    ∀ᶠ n in atTop, weights S z (side T n) (side T n) (side T n) r < 1/3 := by
  let c := exp (2*log (degree r))
  have e := (fuel_zero r).mul_const (c^r)
  rw [zero_mul] at e
  filter_upwards [e.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < (1/3:ℝ)^r))] with n hn
  have p := side_pos hT n
  have a := h n 1 (reach_one _ _) 1 (reach_one _ _)
  simp only [Spectrum.value,one_mul] at a
  have l := thermal_list (S.heat _ _ p p) p
  have u := (u_top l r).trans a
  have v := three S z p p p
  have b := le_hasSum v.first 0 (fun i _ => v.nn i)
  have d := b.trans (show Z F z (side T n) (side T n) (side T n) ≤ c from exp_le_exp.mpr (w n).2)
  by_contra! q
  apply hn.not_ge
  refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) q r).trans ?_
  rw [weight_thermal S z _ p p r,mul_pow]
  exact mul_le_mul u (pow_le_pow_left₀ (v.nn _) d _) (pow_nonneg (v.nn _) _) (fuel_pos _ _).le

lemma Uniform.trace (l : Uniform F z A) (K : ℝ) (e : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ Set.Icc L (K*L), ∀ x ∈ Set.Icc L (K*L), ∀ y ∈ Set.Icc L (K*L),
      |Z F z t x y - exp A| < ε := by
  obtain ⟨d,p,q⟩ := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := A)) ε e
  filter_upwards [l K d p] with L h
  intro t ht x hx y hy
  rw [Z,← Real.dist_eq]
  exact q (by rw [Real.dist_eq]; exact h _ ht _ hx _ hy)

theorem Expanding.integer (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z)
    (l : Uniform F z A) : ∃ d : ℕ, 0 < d ∧ d ≤ r ∧ exp A = d := by
  let V := (range (r+1)).image (fun d : ℕ => (d:ℝ))
  have b : exp A ∈ closure (V : Set ℝ) := by
    refine Metric.mem_closure_iff.mpr fun ε e => ?_
    obtain ⟨n,g,q⟩ := ((h.discard hT w).and
      ((side_top hT).eventually (l.trace 3 (by positivity : 0 < ε/20)))).exists
    have p := side_pos hT n
    have i : side T n ∈ Set.Icc (side T n) (3*side T n) := ⟨le_rfl,by linarith⟩
    obtain ⟨d,f,u⟩ := (three S z p p p).near (q _ i _ i _ i).le
      (q _ ⟨by linarith,by linarith⟩ _ i _ i).le (q _ ⟨by linarith,le_rfl⟩ _ i _ i).le
    have a : d ≤ r := le_of_not_gt fun t => g.not_ge ((f r).mp t)
    refine ⟨↑d,mem_image.mpr ⟨d,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [Real.dist_eq,abs_sub_comm]
    linarith
  rw [V.finite_toSet.isClosed.closure_eq] at b
  obtain ⟨d,hd,eq⟩ := mem_image.mp b
  have m : 0 < (d:ℝ) := (exp_pos A).trans_eq eq.symm
  exact ⟨d,by exact_mod_cast m,Nat.le_of_lt_succ (mem_range.mp hd),eq.symm⟩

end LimitRank

end Exterior
end YMCS.Five
end
