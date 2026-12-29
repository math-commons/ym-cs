import StripMargin
/-! Decay in terms of the norm at time one, using only positive integer samples. -/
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
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {g : ℝ → ℝ} {m a : ℝ}

def Samples (g : ℝ → ℝ) (m : ℝ) :=
  ∀ n k : ℕ, g (n+1) - g (k+1) ≤ exp (-(n:ℝ)*m)*g 1

theorem Laplace.samples (w : Laplace ρ g) (b : ρ (Set.Ioo 0 m) = 0) :
    Samples g m := by
  intro n k
  have i := w.finite (show (0:ℝ) ≤ n+1 by positivity)
  have j := w.finite (show (0:ℝ) ≤ k+1 by positivity)
  have h := w.finite (show (0:ℝ) ≤ 1 by norm_num)
  rw [w.rep (n+1) (by positivity),w.rep (k+1) (by positivity),w.rep 1 (by norm_num),
    ← integral_sub i j,← integral_const_mul]
  refine integral_mono_ae (i.sub j) (h.const_mul _) ?_
  have q : ∀ᵐ x ∂ρ, x ∉ Set.Ioo (0:ℝ) m := by
    exact compl_mem_ae_iff.mpr b
  filter_upwards [w.positive,q] with x u t
  rcases u.eq_or_lt with e|p
  · subst x; simp; positivity
  have a : m ≤ x := le_of_not_gt fun v => t ⟨p,v⟩
  apply le_trans (sub_le_self _ (exp_pos _).le)
  rw [← exp_add]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem sample_heat {ν : FiniteMeasure Heat} (b : (spectral ν : Measure ℝ) (Set.Ioo 0 m) = 0) :
    Samples (heatMoment ν) m := by
  intro n k
  rw [positive_time ν (by positivity : (0:ℝ) < n+1),positive_time ν (by positivity : (0:ℝ) < k+1),
    positive_time ν (by norm_num : (0:ℝ) < 1)]
  exact (spectral_laplace ν).samples b n k

lemma sample_times : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop

lemma Laplace.sample_slice (w : Laplace ρ g) (v : Samples g m) (j : a < m) :
    ρ (Set.Ioc 0 a) = 0 := by
  have q := (((exp_vanish (sub_pos.mpr j)).comp tendsto_natCast_atTop_atTop).mul_const (g 1))
  rw [zero_mul] at q
  apply (measureReal_eq_zero_iff (measure_ne_top ρ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_mul_le_mul_right _ (exp_pos (-a))
  rw [zero_mul]
  refine ge_of_tendsto q ?_
  filter_upwards with n
  have e := (w.vacuum.comp sample_times)
  have r : g (n+1) - ρ.real {0} ≤ exp (-(n:ℝ)*m)*g 1 :=
    le_of_tendsto (e.const_sub (g (n+1))) (.of_forall (v n))
  apply le_of_mul_le_mul_right _ (exp_pos (-(n:ℝ)*a))
  rw [mul_assoc,← exp_add,show -a + -(n:ℝ)*a = -((n:ℝ)+1)*a by ring]
  refine ((w.lower (by positivity) a).trans r).trans_eq ?_
  simp only [Function.comp_apply]
  rw [mul_right_comm,← exp_add,show -(n:ℝ)*(m-a) + -(n:ℝ)*a = -(n:ℝ)*m by ring]

theorem Laplace.samples_iff (w : Laplace ρ g) :
    Samples g m ↔ ρ (Set.Ioo 0 m) = 0 := by
  refine ⟨fun v => ?_,w.samples⟩
  have u (n : ℕ) := w.sample_slice v (show m-1/(n+1:ℝ) < m by
    exact sub_lt_self _ (by positivity))
  refine measure_mono_null (t := ⋃ n : ℕ, Set.Ioc (0:ℝ) (m-1/(n+1:ℝ))) ?_
    (measure_iUnion_null u)
  intro x hx
  obtain ⟨n,e⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
  exact Set.mem_iUnion.mpr ⟨n,hx.1,by linarith⟩

end Strip

end Exterior
end YMCS.Five
end
