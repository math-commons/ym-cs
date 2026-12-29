import StripLaplace
/-! From the two-time estimate to a vanishing spectral projection on the open interval. The upper endpoint is not excluded. -/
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
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {g : ℝ → ℝ} {m a : ℝ}

lemma Laplace.lower (w : Laplace ν g) (p : 0 ≤ s) (a : ℝ) :
    ν.real (Set.Ioc 0 a) * exp (-s*a) ≤ g s - ν.real {0} := by
  let U := ({0} : Set ℝ).indicator (fun _ => (1:ℝ))
  let V := (Set.Ioc (0:ℝ) a).indicator (fun _ => exp (-s*a))
  have h : Integrable U ν := (integrable_const _).indicator (measurableSet_singleton _)
  have k : Integrable V ν := (integrable_const _).indicator measurableSet_Ioc
  have j (x : ℝ) : V x ≤ exp (-s*x) - U x := by
    by_cases e : x = 0
    · subst x; simp [U,V]
    have q : U x = 0 := Set.indicator_of_notMem (show x ∉ ({0}:Set ℝ) from e) _
    rw [q,sub_zero]
    by_cases i : x ∈ Set.Ioc 0 a
    · rw [show V x = exp (-s*a) from Set.indicator_of_mem i _]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left i.2 (neg_nonpos.mpr p))
    rw [show V x = 0 from Set.indicator_of_notMem i _]
    exact (exp_pos _).le
  have c := integral_mono k ((w.finite p).sub h) j
  simp only [Pi.sub_apply] at c
  rw [integral_sub (w.finite p) h,← w.rep s p] at c
  unfold V U at c
  rw [integral_indicator_const _ measurableSet_Ioc,
    integral_indicator_const _ (measurableSet_singleton _),smul_eq_mul,smul_eq_mul,mul_one] at c
  exact c

lemma Laplace.no_slice (w : Laplace ν g) (h : Decays g m) (j : a < m) :
    ν (Set.Ioc 0 a) = 0 := by
  have v := (exp_vanish (sub_pos.mpr j)).mul_const (g 0)
  rw [zero_mul] at v
  apply (measureReal_eq_zero_iff (measure_ne_top ν _)).mp
  refine le_antisymm (ge_of_tendsto v ?_) measureReal_nonneg
  filter_upwards [eventually_ge_atTop 0] with s p
  apply le_of_mul_le_mul_right _ (exp_pos (-s*a))
  refine ((w.lower p a).trans (h _ w.vacuum _ p)).trans_eq ?_
  rw [mul_right_comm,← exp_add,show -s*(m-a)+ -s*a = -s*m by ring]

theorem Laplace.exclusion (w : Laplace ν g) (h : Decays g m) :
    ν (Set.Ioo 0 m) = 0 := by
  have a (n : ℕ) := w.no_slice h (show m-1/(n+1:ℝ) < m by
    exact sub_lt_self _ (by positivity))
  refine measure_mono_null (t := ⋃ n : ℕ, Set.Ioc (0:ℝ) (m-1/(n+1:ℝ))) ?_
    (measure_iUnion_null a)
  intro x hx
  obtain ⟨n,e⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
  exact Set.mem_iUnion.mpr ⟨n,hx.1,by linarith⟩

end Strip

end Exterior
end YMCS.Five
end
