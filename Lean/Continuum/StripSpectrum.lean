import StripEnergy
/-! Spectral exclusion survives a possible contact term. Only strictly positive times enter the proof. -/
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

open MeasureTheory
variable {ν : FiniteMeasure Heat} {m a : ℝ}

lemma vacuum_heat (ν : FiniteMeasure Heat) :
    Tendsto (heatMoment ν) atTop (𝓝 ((spectral ν : Measure ℝ).real {0})) :=
  (spectral_laplace ν).vacuum.congr' ((eventually_gt_atTop 0).mono
    fun _ p => (positive_time ν p).symm)

lemma no_positive_slice (h : Decays (heatMoment ν) m) (j : a < m) :
    (spectral ν : Measure ℝ) (Set.Ioc 0 a) = 0 := by
  have v := (exp_vanish (sub_pos.mpr j)).mul_const (heatMoment ν 0)
  rw [zero_mul] at v
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm (ge_of_tendsto v ?_) measureReal_nonneg
  filter_upwards [eventually_gt_atTop 0] with s p
  have e := h _ (vacuum_heat ν) _ p.le
  rw [positive_time ν p] at e
  apply le_of_mul_le_mul_right _ (exp_pos (-s*a))
  refine (((spectral_laplace ν).lower p.le a).trans e).trans_eq ?_
  rw [mul_right_comm,← exp_add,show -s*(m-a)+ -s*a = -s*m by ring]

theorem no_positive_band (h : Decays (heatMoment ν) m) :
    (spectral ν : Measure ℝ) (Set.Ioo 0 m) = 0 := by
  have a (n : ℕ) := no_positive_slice h (show m-1/(n+1:ℝ) < m by
    exact sub_lt_self _ (by positivity))
  refine measure_mono_null (t := ⋃ n : ℕ, Set.Ioc (0:ℝ) (m-1/(n+1:ℝ))) ?_
    (measure_iUnion_null a)
  intro x hx
  obtain ⟨n,e⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
  exact Set.mem_iUnion.mpr ⟨n,hx.1,by linarith⟩

lemma Laplace.two_times {ρ : Measure ℝ} [IsFiniteMeasure ρ] {g : ℝ → ℝ}
    (w : Laplace ρ g) (p : 0 ≤ s) :
    4 * (g s - g (2*s)) ≤ ρ.real (Set.Ioi 0) := by
  have q : 0 ≤ 2*s := by positivity
  have h : Integrable ((Set.Ioi (0:ℝ)).indicator (fun _ => (1:ℝ))) ρ :=
    (integrable_const _).indicator measurableSet_Ioi
  have b : (fun x => 4*(exp (-s*x) - exp (-(2*s)*x))) ≤ᵐ[ρ]
      (Set.Ioi 0).indicator (fun _ => (1:ℝ)) := by
    filter_upwards [w.positive] with x hx
    rcases hx.eq_or_lt with e|u
    · subst x; simp
    rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from u)]
    rw [show -(2*s)*x = -s*x + -s*x by ring,exp_add]
    nlinarith only [sq_nonneg (exp (-s*x)-1/2)]
  have j := integral_mono_ae (((w.finite p).sub (w.finite q)).const_mul 4) h b
  simp only [Pi.sub_apply] at j
  rw [integral_const_mul,integral_sub (w.finite p) (w.finite q),← w.rep s p,← w.rep _ q,
    integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,mul_one] at j
  exact j

end Strip

end Exterior
end YMCS.Five
end
